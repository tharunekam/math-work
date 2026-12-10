#!/usr/bin/env python3
"""Reproduce the completed independent archive audit. This does not run Lean."""
import argparse,json,pathlib
parser=argparse.ArgumentParser()
parser.add_argument("--zip",required=True)
parser.add_argument("--metadata",required=True)
parser.add_argument("--config",required=True)
parser.add_argument("--formal-manifest",required=True)
parser.add_argument("--output",required=True)
args=parser.parse_args()
CFG=json.loads(pathlib.Path(args.config).read_bytes())
META=json.loads(pathlib.Path(args.metadata).read_bytes())
FORMAL=json.loads(pathlib.Path(args.formal_manifest).read_bytes())
import hashlib, io, pathlib, re, shlex, urllib.request, zipfile
RUN=48444371635
JOB=148804025289
HEAD="e0a565d961edba44edb4b468c148a103daf29673"
WRAPPER="629062dbd833362a4469d5383dda8ac0cd0e1c738a23d2c1332ccef92188af97"
def need(ok,msg):
    if not ok: raise AssertionError(msg)
def sha(b): return hashlib.sha256(b).hexdigest()
run=META["run"]; artifact=META["artifact"]
need(run["id"]==RUN and run["head_sha"]==HEAD and run["status"]=="completed" and run["conclusion"]=="success","wrong run/head/status")
jobs=META["jobs"]["jobs"]
need(any(j["id"]==JOB and j["status"]=="completed" and j["conclusion"]=="success" for j in jobs),"job not successful")
need(artifact["workflow_run"]["id"]==RUN and artifact["workflow_run"]["head_sha"]==HEAD,"artifact binding differs")
archive=pathlib.Path(args.zip).read_bytes()
need(len(archive)==artifact["size_in_bytes"],"ZIP size differs")
need(artifact["digest"]=="sha256:"+sha(archive),"ZIP SHA256 differs from GitHub")
report={"session":CFG["session"],"run":RUN,"job":JOB,"harness_head":HEAD,"candidate":CFG["candidate_commit"],"upstream_base":CFG["upstream_base"],"artifact":artifact["id"],"zip_bytes":len(archive),"zip_sha256":sha(archive),"checks":[]}
def decode_msgs(trace):
    active=None; values=[]
    for line in trace.splitlines(keepends=True):
        if active is None:
            if not line.startswith("+ MSGS="): continue
            active=line[2:]
        else: active+=line
        try: words=shlex.split(active,posix=True)
        except ValueError: continue
        need(len(words)==1 and words[0].startswith("MSGS="),"ambiguous shell assignment")
        value=words[0][5:]
        if value: values.append(value)
        active=None
    need(len(values)==1,"not one complete nonempty MSGS assignment")
    return values[0]
with zipfile.ZipFile(io.BytesIO(archive)) as z:
    names=z.namelist()
    need(len(names)==len(set(names)),"duplicate ZIP members")
    for name in names:
        p=pathlib.PurePosixPath(name)
        need(not p.is_absolute() and ".." not in p.parts,"unsafe ZIP member")
    def raw(p):
        need(p in names,"missing member "+p)
        return z.read(p)
    def obj(p): return json.loads(raw(p))
    need(raw("setup/harness.sha").decode().strip()==HEAD,"harness SHA mismatch")
    need(raw("setup/candidate.sha").decode().strip()==CFG["candidate_commit"],"candidate SHA mismatch")
    need(obj("stock/config.json")==CFG,"config mismatch")
    need(sha(raw("stock/stock-check.sh"))==WRAPPER,"wrapper mismatch")
    summary=obj("stock/summary.json")
    need(summary["status"]=="three_stock_acceptances" and len(summary["checks"])==3,"summary missing three acceptances")
    bindings={}
    for path,pin in [(x["path"],x) for x in CFG["sources"]]+list(CFG["trusted_inputs"].items()):
        data=raw("stock/inputs/"+path)
        blob=hashlib.sha1(b"blob "+str(len(data)).encode()+b"\0"+data).hexdigest()
        need(len(data)==pin["bytes"] and sha(data)==pin["sha256"] and blob==pin["git_blob"],"input mismatch "+path)
        bindings[path]={"bytes":len(data),"sha256":sha(data),"git_blob":blob}
    final=obj("stock/final-source-integrity.json")
    need(final["candidate"]==CFG["candidate_commit"] and final["upstream_base"]==CFG["upstream_base"] and final["clean"],"final source integrity mismatch")
    deps=obj("stock/dependencies.json")
    need(deps["formal_commit"]==CFG["formal_commit"] and CFG["lean_commit"] in deps["lean_version"],"compiler/FC pin differs")
    expected_packages={p["name"]:p["rev"] for p in FORMAL["packages"]}
    need(deps["package_commits"]==expected_packages,"dependency package mismatch")
    compiler=obj("setup/compiler.json")
    need(compiler==deps["compiler_receipt"],"compiler preparation and checking receipts differ")
    need(compiler["archive_url"]==CFG["lean_archive_url"] and compiler["archive_sha256"]==CFG["lean_archive_sha256"],"compiler archive differs")
    for number,entry in enumerate(CFG["checks"],1):
        prefix=f"stock/{number:02d}-{entry['label']}/"
        v=obj(prefix+"verdict.json")
        need(int(raw(prefix+"check.exit").decode().strip())==0,"nonzero stock exit")
        need(v["ok"] is True and v["verdict"]=="accepted" and v["errors"]==[],"stock verdict not accepted")
        need(v["file"]==entry["path"] and v["target"]==entry["target"] and v["theorem"]==entry["theorem"],"wrong exact registered target")
        need(v["reason"]=="kernel accepted; axioms within propext, Classical.choice, Quot.sound","different acceptance reason")
        value=decode_msgs(raw(prefix+"stock.xtrace.log").decode("utf-8"))
        need(raw(prefix+"lean-messages.jsonl").decode("utf-8")==value+"\n","saved Lean messages differ from original shell trace")
        ms=[json.loads(s) for s in value.splitlines() if s.strip()]
        need(all(isinstance(m,dict) for m in ms),"non-message data")
        marks=[(i,m) for i,m in enumerate(ms) if re.fullmatch(r"OMA_AUDIT_[0-9a-f]{32}",str(m.get("data","")))]
        need(len(marks)==1,"nonce not unique")
        idx,marker=marks[0]; file=marker.get("fileName"); line=marker.get("pos",{}).get("line")
        need(re.fullmatch(r"OMASubmission_[0-9]+\.lean",str(file)) is not None,"bad submission file")
        def at(m,l):
            p=m.get("pos",{})
            return m.get("fileName")==file and m.get("severity")=="information" and not m.get("caption") and p.get("line")==l and p.get("column")==0
        need(isinstance(line,int) and at(marker,line),"nonce not an authentic information position")
        guards=[m for m in ms if at(m,line-1) and m.get("data")=="OMA guard: ok"]
        need(len(guards)==1,"missing authentic guard line")
        shaped=[m for m in ms[idx+1:] if re.search(r"depends? on (any )?axioms",str(m.get("data","")))]
        need(len(shaped)==1 and at(shaped[0],line+1),"axiom report wrong line or duplicated")
        text=shaped[0]["data"].rstrip(); th=entry["theorem"]
        if text=="'"+th+"' does not depend on any axioms": axioms=[]
        else:
            match=re.fullmatch(re.escape("'"+th+"'")+r" depends on axioms: \[([^\]]*)\]",text)
            need(match is not None,"wrong named axiom report")
            axioms=[a.strip() for a in match.group(1).replace("\n"," ").split(",") if a.strip()]
        need(set(axioms)<={"propext","Classical.choice","Quot.sound"},"forbidden axiom")
        need(not any(m.get("severity")=="error" for m in ms),"compiler error in raw messages")
        result=obj(prefix+"result.json")
        report["checks"].append({"file":entry["path"],"target":entry["target"],"theorem":th,"verdict":"accepted","exit_code":0,"raw_message_count":len(ms),"guard_message":guards[0],"nonce":marker["data"],"axiom_message":shaped[0],"axioms":axioms,"warnings":sum(m.get("severity")=="warning" for m in ms),"elapsed_seconds":result["elapsed_seconds"],"finished":result["finished"]})
    report["verified_input_bindings"]=bindings
    report["compiler"]=compiler
    report["formal_commit"]=deps["formal_commit"]
    report["package_commits"]=deps["package_commits"]
    report["trusted_guard_sha256"]=CFG["trusted_inputs"]["tools/oma_guard.lean"]["sha256"]
    report["checker_sha256"]=CFG["trusted_inputs"]["tools/check.sh"]["sha256"]
    report["wrapper_sha256"]=WRAPPER
    report["status"]="INDEPENDENTLY_VERIFIED_THREE_CURRENT_STOCK_ACCEPTANCES"
    report["publication"]="No filing; original signed prerequisite64510 queue priority is separate."
    report["zip_member_count"]=len(names)
    report["source_integrity_after_checks"]=True
    base=pathlib.Path(args.output)
    try:
        base.mkdir(parents=True,exist_ok=True)
        (base/"axial-current-stock-48444371635.zip").write_bytes(archive)
        (base/"final-metadata.json").write_text(json.dumps(META,indent=2)+"\n")
        (base/"independent-artifact-audit.json").write_text(json.dumps(report,indent=2,ensure_ascii=False)+"\n")
        report["saved_directory"]=str(base)
    except OSError as exc: report["local_save_error"]=str(exc)
print(json.dumps(report,ensure_ascii=False))
