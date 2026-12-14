#!/usr/bin/env python3
"""Authenticate exact bounded job-log transports; never execute Lean or update refs."""
import base64, hashlib, json, re
from pathlib import Path, PurePosixPath

ROOT=Path(__file__).resolve().parent
def need(ok,msg):
    if not ok: raise RuntimeError(msg)
def unique(pairs):
    out={}
    for k,v in pairs:
        need(k not in out,"duplicate JSON key: "+k)
        out[k]=v
    return out
def parse(data): return json.loads(data,object_pairs_hook=unique)
def digest(raw):
    return {"bytes":len(raw),"sha256":hashlib.sha256(raw).hexdigest(),
            "git_blob":hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()}
def matches(raw,spec):
    d=digest(raw)
    return all(d[k]==spec[k] for k in d)
def path_ok(name):
    p=PurePosixPath(name)
    return bool(name) and not p.is_absolute() and ".." not in p.parts and "\\" not in name and str(p)==name
def write(path,raw):
    path.parent.mkdir(parents=True,exist_ok=True)
    if path.exists(): need(path.read_bytes()==raw,"changed output "+str(path))
    else: path.write_bytes(raw)
def encoded(obj): return (json.dumps(obj,indent=2,sort_keys=True)+"\n").encode()
config=parse((ROOT/"transport-config.json").read_text())
external={"session_id":config["session_id"],"control_commit":config["control_commit"],
          "claim_commit":config["claim_commit"],"rows":{}}
summaries={}
for key,expected in config["rows"].items():
    row=int(key); root=ROOT/("row"+key)
    run=parse((root/"run.json").read_text());jobs=parse((root/"jobs.json").read_text())
    artifacts=parse((root/"artifacts.json").read_text())
    need(run["id"]==expected["run_id"] and run["head_sha"]==config["control_commit"],"actual run origin")
    need(run["status"]=="completed" and run["conclusion"]=="success" and run["event"]=="push","actual success event")
    need(run["head_branch"]=="swarm/problem-Erdos1052.erdos_1052" and run["repository"]["full_name"]=="tharunekam/math-work","actual branch/repository")
    need(run["path"]==".github/workflows/e1052-row"+key+"-b3e8.yml","actual workflow path")
    need(jobs["total_count"]==len(jobs["jobs"])==1 and jobs["jobs"][0]["id"]==expected["job_id"],"actual job identity")
    job=jobs["jobs"][0]
    need(job["run_id"]==run["id"] and job["head_sha"]==config["control_commit"] and job["status"]=="completed" and job["conclusion"]=="success","actual job success")
    need(artifacts["total_count"]==len(artifacts["artifacts"])==1,"exact artifact count")
    artifact=artifacts["artifacts"][0]
    need(artifact["workflow_run"]["id"]==run["id"] and artifact["workflow_run"]["head_sha"]==config["control_commit"],"artifact origin")
    need(artifact["name"]=="e1052-row"+key+"-b3e8-"+str(run["id"])+"-"+str(run["run_attempt"]),"artifact name")
    rawlog=(root/"job.log").read_bytes(); log=rawlog.decode("utf-8")
    need(log.encode()==rawlog,"job log UTF8 roundtrip")
    prefix="H3_ROW"+key+"_"
    markers={"EVIDENCE_JSON":[],"SOURCE_CHUNK":[],"RESULT":[]}
    for line in log.splitlines():
        match=re.fullmatch(r"\ufeff?\d{4}-\d{2}-\d{2}T\S+Z "+prefix+r"(EVIDENCE_JSON|SOURCE_CHUNK|RESULT)=(.*)",line)
        if not match: continue
        kind,body=match.groups()
        need(len(body.encode()) <= (1000000 if kind=="EVIDENCE_JSON" else 50000),"bounded marker line")
        markers[kind].append(parse(body))
    need(len(markers["EVIDENCE_JSON"])==len(markers["RESULT"])==1,"exact one result/evidence marker")
    payload=markers["EVIDENCE_JSON"][0];result=markers["RESULT"][0]
    need(payload["schema_version"]==1 and payload["omitted"]==[] and payload["max_json_bytes"]==1000000,"complete text transport")
    need(result["status"]=="passed" and result["whole_H3_proved"] is False and result["stock_verdict"] is None,"honest finite proof verdict")
    need(result["control_commit"]==config["control_commit"] and result["claim_commit"]==config["claim_commit"],"result origin")
    need(result["github_run_id"]==str(run["id"]) and result["github_run_attempt"]==str(run["run_attempt"]),"result run")
    package=expected["template_package"]
    need(package["row"]==row and package["claim_commit"]==config["claim_commit"],"expected package scope")
    fileIndex={};texts={}
    for name,spec in payload["files"].items():
        need(path_ok(name),"safe text path")
        need(isinstance(spec["text"],str),"text type")
        raw=spec["text"].encode()
        need(matches(raw,spec),"exact text digest "+name)
        fileIndex[name]=digest(raw);texts[name]=raw
        write(root/"log-transport"/name,raw)
    def item(name):
        need(name in texts,"required exact text "+name)
        return parse(texts[name])
    pipeline=item("pipeline-result.json")
    need(result==pipeline,"literal pipeline transport")
    canonical=item("verification/result.json")
    manifest=item("source-manifest.json")
    binding=item("input-binding.json")
    need(hashlib.sha256(texts["verification/result.json"]).hexdigest()==result["canonical_result_sha256"],"canonical result binding")
    need(hashlib.sha256(texts["source-manifest.json"]).hexdigest()==result["source_manifest_sha256"],"source manifest binding")
    need(binding["original_row"]==result["row"]==expected["expected_original_row"],"exact complete claimed original row")
    need(binding["original_source"]=={k:package["original_row_source"][k] for k in ["bytes","git_blob","sha256"]},"original source equality")
    need(binding["control_commit"]==config["control_commit"] and binding["claim_commit"]==config["claim_commit"],"input provenance")
    streams=0
    for directory in ["bootstrap-receipts","verification"]:
        for command in item(directory+"/commands.json"):
            need(command["status"]=="passed" and command["exit_code"]==0 and command["failure_reason"] is None,"actual passing command")
            for kind in ["stdout","stderr","resources"]:
                spec=command[kind];name=directory+"/"+spec["path"]
                need(name in texts and len(texts[name])==spec["bytes"] and hashlib.sha256(texts[name]).hexdigest()==spec["sha256"],"exact command stream")
                streams+=1
    source_chunks={}
    for chunk in markers["SOURCE_CHUNK"]:
        name=chunk["path"];need(path_ok(name) and name.startswith("proof-source/"),"source path")
        need(chunk["encoding"]=="base64" and 1<=chunk["parts"]<=1024 and 0<=chunk["index"]<chunk["parts"],"source framing")
        part=base64.b64decode(chunk["data"],validate=True)
        need(len(part)<=24000 and hashlib.sha256(part).hexdigest()==chunk["part_sha256"],"source part digest")
        record=source_chunks.setdefault(name,{"parts":{},"spec":{k:chunk[k] for k in ["bytes","sha256","git_blob","parts"]}})
        need(record["spec"]=={k:chunk[k] for k in record["spec"]},"consistent source metadata")
        need(chunk["index"] not in record["parts"],"unique source chunk")
        record["parts"][chunk["index"]]=part
    sourceIndex={}
    for name,record in source_chunks.items():
        need(set(record["parts"])==set(range(record["spec"]["parts"])),"complete source framing")
        raw=b"".join(record["parts"][n] for n in range(record["spec"]["parts"]))
        need(matches(raw,record["spec"]),"complete source digest")
        text=raw.decode("utf-8");need(text.encode()==raw,"source UTF8 roundtrip")
        sourceIndex[name]=digest(raw)
        write(root/"source-transport"/name.removeprefix("proof-source/"),raw)
        peer="verification/project/"+name.removeprefix("proof-source/")
        if peer in texts: need(texts[peer]==raw,"matching duplicate literal source")
    generated=item("bootstrap/row"+key+"-generated-manifest.json")
    expected_sources={"proof-source/"+p["path"] for p in generated["files"]}
    expected_sources.add("proof-source/review/Row"+key+"Contract.lean")
    need(set(sourceIndex)==expected_sources,"complete owned source set")
    need(canonical["commands_passed"]==canonical["commands_total"]==result["commands_passed"],"complete proof command count")
    ext={"run":run,"jobs":jobs,"artifacts":artifacts,"result":result,"fileIndex":fileIndex,
         "sourceIndex":sourceIndex,"joblog_sha256":hashlib.sha256(rawlog).hexdigest(),
         "joblog_bytes":len(rawlog),"template_package":package,"transport_verified":True}
    external["rows"][key]=ext
    write(root/"full-text-receipts.json",encoded(payload))
    write(root/"source-transport-index.json",encoded(sourceIndex))
    summary={"row":row,"run_id":run["id"],"job_id":job["id"],"control_commit":config["control_commit"],
             "text_files":len(fileIndex),"source_files":len(sourceIndex),"source_chunks":len(markers["SOURCE_CHUNK"]),
             "command_streams":streams,"proof_commands":result["commands_passed"],"axiom_reports":result["axiom_reports"],
             "segments":result["segments"],"full_zip_authentication":"pending separate checker"}
    summaries[key]=summary;write(root/"log-authentication.json",encoded(summary))
write(ROOT/"external-authenticated.json",encoded(external))
write(ROOT/"transport-authentication.json",encoded(summaries))
print(json.dumps(summaries,indent=2,sort_keys=True))
