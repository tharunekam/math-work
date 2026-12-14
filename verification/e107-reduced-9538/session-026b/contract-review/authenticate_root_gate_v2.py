#!/usr/bin/env python3
"""Authenticate one actual E107 root-gate transcript; optionally read all binary payloads.

Never executes archived code, Lean, a checker, or a workflow. The only subprocess
is read-only git show for the exact hosted control commit. A compact-only PASS
explicitly does not authenticate excluded native payloads or original ZIP bytes.
"""
import argparse
import base64
import gzip
import hashlib
import importlib.util
import io
import json
import math
from pathlib import Path, PurePosixPath
import re
import stat
import subprocess
import sys
import tarfile
import zipfile

RUN = 49248379289
JOB = 151511960620
WORKFLOW_ID = 453208432
HEAD = "6e3d55980085991e7a32fd478e690f8e9ffee5ed"
REPO = "tharunekam/math-work"
WORKFLOW = ".github/workflows/e107-root-group-integration-1754.yml"
BASE = "verification/e107-reduced-9538/session-1754/root-group-gate/"
SOURCE_HEAD = "02debd1b82682de8c110cbc7f93986bebf99f1ac"
COMPILER = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
ROOT = "OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R2"
TARGET = "OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1.H2"
GROUPS = [0,163,256,366,376,434,512,657,716,768,883]
MODULES = ["E107Quadrant1Close8f15", "E107Quadrant2Assembly8f15", "E107Quadrant3Close5a57",
           "E107Quadrant4Close5a57", "E107RegisteredH2Assembly1754", "E107RegisteredH2Audit1754"]
TERMS = [ROOT+".main", "E107Quadrant1_8f15.closed", "E107Quadrant2_8f15.closed",
         "E107Quadrant3_5a57.closed", "E107Quadrant4_5a57.closed", "E107RegisteredH2_1754.closed"]
FLAGS = ["--root=.", "-j1", "-M24000", "-DElab.async=false", "-DwarningAsError=true",
         "-DautoImplicit=false", "-DrelaxedAutoImplicit=false", "--json"]
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
PINS = {
    "request.json": "759833445918db3f3a4ada0d5a49f878bc275e0263ffb59eb9a55ead454c2856",
    "root-group-check.py": "25893fffc8c9320d8e087dba1a4b4a36195d8db570540137b0c44c1022a14c43",
    "bootstrap-runtime.py": "79a99a96210a417ca1bc1d29d4265a260be8a82a5c34a02a9f34e777464374c6",
    "workflow.yml": "d8d5bc1384c5204f45c7663bd9ce818412223b9309ca4875f3281e52702ae69b",
    "emit-text-evidence.py": "9461462aa115c802a2df70b3d803a63e7846841d94c8ee6f2bfcfff8159db581",
}
SERIALIZER_SHA = "a78bb4583a9746dea78570c1885500356da9bd1ecebdcb199645cf42709d890d"
SERIALIZER_BLOB = "be31567876a7965f01e6ff17f19709298b70caa8"
RANGE_HELPER_SHA = "7fb04b8c2a93e186a4ccd49dbc61aa212b4af9af1770379a5eb6eb8b17fadcf5"
REPORT = {"schema":"e107-026b-independent-root-gate-authentication-v1", "complete":False,
          "status":"REJECTED_OR_INCOMPLETE", "failure":None, "checks":0,
          "fresh_lean_execution":False,"remote_mutation":False,"full_binary_payloads_authenticated":False,
          "original_zip_bytes_authenticated":False,"upstream_official_acceptance":False,
          "publication_performed":False}


def need(ok, message):
    REPORT["checks"] += 1
    if not ok: raise ValueError(message)


def ident(raw):
    return {"bytes":len(raw),"sha256":hashlib.sha256(raw).hexdigest(),
            "git_blob":hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()}


def pin(raw, expected, label):
    got=ident(raw)
    need(all(got[k]==expected[k] for k in got), "byte binding: "+label)
    return got


def parse(raw):
    def pairs(items):
        obj={}
        for k,v in items:
            need(k not in obj,"duplicate JSON key: "+k)
            obj[k]=v
        return obj
    return json.loads(raw,object_pairs_hook=pairs)


def safe(name):
    p=PurePosixPath(name)
    need(isinstance(name,str) and bool(name) and not p.is_absolute() and
         ".." not in p.parts and "\\" not in name and "\0" not in name and
         p.as_posix()==name.rstrip("/"), "unsafe archive member")
    return name


def stream_identity(stream, size):
    sha=hashlib.sha256(); blob=hashlib.sha1(b"blob "+str(size).encode()+b"\0")
    count=0; header=b""
    for block in iter(lambda:stream.read(1<<20),b""):
        if len(header)<96: header=(header+block)[:96]
        sha.update(block);blob.update(block);count+=len(block)
    need(count==size,"stream size mismatch")
    return {"bytes":count,"sha256":sha.hexdigest(),"git_blob":blob.hexdigest()},header


def zip_inventory(z):
    rows={}
    for info in z.infolist():
        safe(info.filename)
        need(info.filename not in rows,"duplicate ZIP path")
        need(not stat.S_ISLNK(info.external_attr>>16),"ZIP symlink")
        rows[info.filename]=info
    return rows


def native_header(header, size):
    need(size>88 and header[:5]==b"olean" and header[5]==2 and header[6] in (0,1),
         "not a genuine ordinary v2 Lean object")
    need(header[7:40]==b"4.33.1"+b"\0"*27 and header[40:80]==COMPILER.encode(),
         "native serialized compiler differs")
    address=int.from_bytes(header[80:88],"little")
    need(address!=0 and address%8==0,"invalid native object base address")


def loader(family, module):
    stem=module.rsplit(".",1)[-1]
    loaded={stem+s for s in [".olean",".olean.private",".olean.server"]}
    metadata={n+".hash" for n in loaded}
    need(stem+".olean" in family and set(family)<=loaded|metadata,
         "unknown native family member")
    need(all(n[:-5] in family for n in set(family)&metadata),"orphan hash sidecar")
    return {n:family[n] for n in sorted(set(family)&loaded)}


def git_file(repo, commit, path):
    need(re.fullmatch(r"[0-9a-f]{40}",commit) is not None,"unbound Git commit")
    safe(path)
    p=subprocess.run(["git","-C",str(repo),"show",commit+":"+path],capture_output=True,timeout=120)
    need(p.returncode==0 and p.stderr==b"","read-only immutable Git lookup failed: "+path)
    return p.stdout


def actual_metadata(args):
    run=parse(args.run_json.read_bytes()); jobs=parse(args.jobs_json.read_bytes())
    artifacts=parse(args.artifacts_json.read_bytes())
    need(run["id"]==RUN and run["head_sha"]==HEAD and run["workflow_id"]==WORKFLOW_ID and
         run["run_attempt"]==1 and run["event"]=="push" and run["path"]==WORKFLOW and
         run["repository"]["full_name"]==REPO and run["status"]=="completed",
         "actual terminal run identity differs")
    need(jobs["total_count"]==len(jobs["jobs"])==1,"actual jobs inventory differs")
    job=jobs["jobs"][0]
    need(job["id"]==JOB and job["run_id"]==RUN and job["head_sha"]==HEAD and
         job["status"]=="completed" and job["name"]=="registered-h2","actual job identity differs")
    need(artifacts["total_count"]==len(artifacts["artifacts"]),"artifact API count differs")
    matches={}
    for kind in ["text","full"]:
        found=[a for a in artifacts["artifacts"] if a["name"]==f"e107-root-group-{kind}-1754-{RUN}-1"]
        need(len(found)==1,"missing or duplicate actual "+kind+" artifact")
        a=found[0]
        need(a["expired"] is False and a["workflow_run"]["id"]==RUN and
             a["workflow_run"]["head_sha"]==HEAD and re.fullmatch(r"sha256:[0-9a-f]{64}",a["digest"]),
             "actual artifact metadata differs")
        matches[kind]=a
    REPORT["github"]={"run_id":RUN,"job_id":JOB,"workflow_id":WORKFLOW_ID,"head_sha":HEAD,
                      "run_conclusion":run["conclusion"],"job_conclusion":job["conclusion"]}
    metadata_paths=[args.run_json,args.jobs_json,args.artifacts_json]
    if args.job_log:metadata_paths.append(args.job_log)
    REPORT["actual_metadata"]={str(p.name):ident(p.read_bytes()) for p in metadata_paths}
    return run,job,matches


def read_compact(args, meta):
    raw=args.text_zip.read_bytes()
    need(len(raw)==meta["size_in_bytes"] and hashlib.sha256(raw).hexdigest()==meta["digest"][7:],
         "compact outerZIP API digest differs")
    with zipfile.ZipFile(io.BytesIO(raw)) as z:
        rows=zip_inventory(z)
        files=[n for n,i in rows.items() if not i.is_dir()]
        manifests=[n for n in files if PurePosixPath(n).name=="manifest.json"]
        need(len(manifests)==1,"compact manifest ambiguous")
        prefix=manifests[0][:-len("manifest.json")]
        need(set(files)=={prefix+"manifest.json",prefix+"text-evidence.tar.gz"},"compact outer inventory differs")
        manifest=parse(z.read(prefix+"manifest.json")); tarbytes=z.read(prefix+"text-evidence.tar.gz")
    need(manifest["schema"]=="e107-root-actual-text-export-v1" and manifest["proof_acceptance"] is False
         and manifest["source"]=="ACTUAL_EXECUTED_BUNDLE_BYTES","wrong actual text export schema")
    pin(tarbytes,manifest["archive"],"text tar.gz")
    # gzip.decompress validates every gzip CRC and uncompressed size; tar never executes.
    payload=gzip.decompress(tarbytes); packet={}
    with tarfile.open(fileobj=io.BytesIO(payload),mode="r:") as t:
        for member in t:
            safe(member.name)
            need(member.isfile() and member.name not in packet,"nonregular or duplicate text tar member")
            packet[member.name]=t.extractfile(member).read()
    expected={row["path"]:row for row in manifest["members"]}
    need(len(expected)==len(manifest["members"]) and set(expected)==set(packet),"text inventory differs")
    for name,data in packet.items(): pin(data,expected[name],name)
    # The complete API-bound artifact is primary evidence. If the separately
    # available job log is supplied, also verify its lossless export. The host
    # log service may reject these multi-megabyte exports; never invent one.
    REPORT["job_log_export_independently_authenticated"]=False
    if args.job_log:
        lines=[re.sub(r"^\d{4}-\d\d-\d\dT\S+Z\s+","",line) for line in args.job_log.read_text().splitlines()]
        begins=[(i,line) for i,line in enumerate(lines) if line.startswith("E107_ROOT_TEXT_EXPORT_BEGIN ")]
        ends=[i for i,line in enumerate(lines) if line=="E107_ROOT_TEXT_EXPORT_END"]
        need(len(begins)==len(ends)==1 and begins[0][0]<ends[0],"incomplete or duplicate actual export log")
        marker=parse(begins[0][1].split(" ",1)[1]); pin(tarbytes,marker,"job-log actual export")
        need(marker["members"]==len(packet),"log export member count differs")
        chunks=[]
        for line in lines[begins[0][0]+1:ends[0]]:
            m=re.fullmatch(r"E107_ROOT_TEXT_EXPORT_CHUNK (\d+) ([A-Za-z0-9+/=]+)",line)
            if m:
                need(int(m.group(1))==len(chunks),"log export chunk gap or reordering")
                chunks.append(m.group(2))
        need(base64.b64decode("".join(chunks),validate=True)==tarbytes,"actual log and ZIP text payload differ")
        REPORT["job_log_export_independently_authenticated"]=True
    REPORT["compact_artifact"]={"id":meta["id"],**ident(raw),"tar_gzip":ident(tarbytes),"members":len(packet)}
    return packet,manifest


def controls(args, packet):
    for name,digest in PINS.items():
        raw=packet["reviewed-controls/"+name]
        need(hashlib.sha256(raw).hexdigest()==digest,"unreviewed executing control: "+name)
        need(git_file(args.repo,HEAD,BASE+name)==raw,"executing control not immutable Git bytes")
    workflow=packet["context/executed-workflow.yml"]
    need(workflow==packet["reviewed-controls/workflow.yml"]==git_file(args.repo,HEAD,WORKFLOW),
         "actual executing workflow provenance differs")
    context=parse(packet["context/run.json"])
    gh={"GITHUB_REPOSITORY":REPO,"GITHUB_RUN_ID":str(RUN),"GITHUB_RUN_ATTEMPT":"1","GITHUB_SHA":HEAD}
    need(all(context[k]==v for k,v in gh.items()) and context["GITHUB_WORKFLOW_SHA"]==HEAD,
         "actual workflow context differs")
    request=parse(packet["reviewed-controls/request.json"])
    need(request["enabled"] is True and request["target"]==TARGET and
         request["execution"]["new_module_order"]==MODULES and
         request["execution"]["strict_compiler_flags"]==FLAGS,"enabled request contract differs")
    graph_spec=request["source_graph"]; graphraw=packet["reviewed-controls/"+graph_spec["path"].removeprefix(BASE)]
    pin(graphraw,graph_spec,"immutable75-module graph"); graph=parse(graphraw)
    rows={r["module"]:r for r in graph["modules"]}
    need(len(rows)==len(graph["modules"])==75 and graph["target"]==TARGET,"wrong graph")
    for spec in [q["source"] for q in request["quadrants"]]+[request["assembly"],request["audit"]]:
        path=spec.get("source_path",spec.get("path"))
        pin(git_file(args.repo,SOURCE_HEAD,path),spec,"immutable fresh source "+path)
    REPORT["controls"]={name:ident(packet["reviewed-controls/"+name]) for name in PINS}
    REPORT["source_graph"]=ident(graphraw)
    return request,rows,gh


def runtime(packet,request,gh):
    raw=packet["runtime-setup/receipt.json"]; report=parse(raw)
    need(report["schema"]=="e107-runtime-bootstrap-receipt-v1" and
         all(report[k] is True for k in ["complete","executed","official_archive_digest_verified","original_formal_module_built"])
         and report["failure"] is None and report["independently_authenticated"] is False
         and report["github"]==gh,"actual standard runtime bootstrap incomplete")
    need(report["runtime"]==request["runtime"] and
         report["lean_archive_sha256"]==request["runtime"]["lean_archive_sha256"]
         and report["base_build_target"]=="+FormalConjectures.ErdosProblems.«107»",
         "runtime pins or numeric module target differ")
    pin(packet["reviewed-controls/bootstrap-runtime.py"],report["recipe"],"executed bootstrap recipe")
    pin(packet["reviewed-controls/request.json"],report["reviewed_request"],"bootstrap request")
    cmds=report["commands"]; labels=[c["label"] for c in cmds]
    fixed=["formal-head","official-lean-download","official-lean-extract","lean-version","pinned-mathlib-cache"]
    need(labels[:5]==fixed and labels[-2:]==["formal-erdos107-base","formal-clean"]
         and len(labels)==len(set(labels)),"runtime command sequence differs")
    middle=labels[5:-2]
    need(len(middle)%2==0 and all(middle[i].startswith("package-") and middle[i].endswith("-head")
         and middle[i+1]==middle[i][:-5]+"-clean" for i in range(0,len(middle),2)),"runtime package sequence differs")
    lean_bin=report["lean_bin"]; formal=cmds[0]["cwd"]; runtime_home=str(PurePosixPath(lean_bin).parent.parent)
    def expected(c):
        label=c["label"]
        if label=="formal-head": return ["git","rev-parse","HEAD"],formal,1800
        if label=="official-lean-download": return ["curl","--fail","--silent","--show-error","--location","--retry","3","--output",runtime_home+"/lean-4.33.1-linux.tar.zst","https://github.com/leanprover/lean4/releases/download/v4.33.1/lean-4.33.1-linux.tar.zst"],runtime_home,1200
        if label=="official-lean-extract": return ["tar","--zstd","-xf",runtime_home+"/lean-4.33.1-linux.tar.zst"],runtime_home,1200
        if label=="lean-version": return [lean_bin+"/lean","--version"],formal,1800
        if label=="pinned-mathlib-cache": return [lean_bin+"/lake","exe","cache","get"],formal,1800
        if label=="formal-erdos107-base": return [lean_bin+"/lake","build","+FormalConjectures.ErdosProblems.«107»"],formal,1800
        if label=="formal-clean": return ["git","diff","--name-only","HEAD","--"],formal,1800
        pkg=label[len("package-"):].rsplit("-",1)[0]
        need(re.fullmatch(r"[A-Za-z0-9_-]+",pkg) is not None,"bad runtime package name")
        return (["git","rev-parse","HEAD"] if label.endswith("-head") else
                ["git","diff","--name-only","HEAD","--"]),formal+"/.lake/packages/"+pkg,1800
    for c in cmds:
        argv,cwd,timeout=expected(c)
        need(c["argv"]==argv and c["cwd"]==cwd and c["executed_argv"]==["timeout","--kill-after=30s",str(timeout)+"s"]+argv
             and c["completed"] is True and c["exit_code"]==0 and math.isfinite(c["seconds"]) and c["seconds"]>=0,
             "actual runtime command mismatch: "+c["label"])
        for suffix in ["stdout","stderr"]:
            path=c[suffix]["path"]; need(path.startswith("_run/runtime-setup/"),"runtime raw path escaped")
            data=packet[path.removeprefix("_run/")];pin(data,c[suffix],"runtime rawstream")
        stdout=packet[c["stdout"]["path"].removeprefix("_run/")]
        if c["label"]=="formal-head": need(stdout.decode().strip()==request["runtime"]["commit"],"runtime formalHEAD mismatch")
        if c["label"].endswith("-clean"): need(stdout==b"","runtime tracked source modified")
        if c["label"]=="lean-version": need(b"4.33.1" in stdout and COMPILER[:12].encode() in stdout,"runtime version output mismatch")
        if c["label"]=="package-mathlib-head": need(stdout.decode().strip()==request["runtime"]["mathlib_commit"],"mathlib runtime head mismatch")
    need("package-mathlib-head" in labels,"missing actual mathlib HEAD check")
    REPORT["runtime"]={"receipt":ident(raw),"commands":len(cmds),"pins":request["runtime"],
                       "boundary":"TRUSTED_STANDARD_RUNTIME_WITH_SOURCE_BOUND_HOSTED_EXECUTION",
                       "runtime_executable_payloads_in_this_artifact":False}
    return report,lean_bin,formal


def original_reports(packet,request):
    need([g["group"] for g in request["groups"]]==GROUPS,"wrong original groups")
    all_exports={}; reports={}
    for p in request["groups"]:
        group=p["group"]; spec=p["acceptance_report"]
        data=packet["reviewed-controls/"+spec["path"].removeprefix(BASE)];pin(data,spec,"original acceptance")
        report=parse(data);a=p["artifact"]
        need(report["complete"] is True and report["failure"] is None and report["external_artifact_authenticated"] is True
             and report["group"+str(group)+"_closed"] is True and report["artifact_sha256"]==a["sha256"]
             and report["summary_sha256"]==p["receipt"]["sha256"]
             and report["stock_sequence_accepted"] is True and report["strict_native_sequence_accepted"] is True,
             "original accepted source cohort differs")
        need(all(set(row["axioms"])<=ALLOWED for row in report["public_axiom_reports"]),"original custom axiom")
        folder="originals/group"+str(group)+"/"
        run=parse(packet[folder+"run.json"]);jobs=parse(packet[folder+"jobs.json"]);meta=parse(packet[folder+"artifact.json"])
        need(run["id"]==a["run_id"] and run["run_attempt"]==a["attempt"] and run["head_sha"]==a["head_sha"]
             and run["workflow_id"]==a["workflow_id"] and run["status"]=="completed" and run["conclusion"]=="success",
             "original run metadata differs")
        selected=[j for j in jobs["jobs"] if j["id"]==a["job_id"]]
        need(len(selected)==1 and selected[0]["run_id"]==a["run_id"] and selected[0]["conclusion"]=="success",
             "original job metadata differs")
        need(meta["id"]==a["artifact_id"] and meta["size_in_bytes"]==a["bytes"] and
             meta["digest"]=="sha256:"+a["sha256"] and meta["name"]==a["name"] and meta["expired"] is False
             and meta["workflow_run"]["id"]==a["run_id"] and meta["workflow_run"]["head_sha"]==a["head_sha"],
             "original artifact metadata differs")
        reports[group]=report
        for row in p["exports"]:
            all_exports.setdefault(row["module"],[]).append((group,row))
    need(len(all_exports)==69,"wrong original reused closure inventory")
    chosen={name:next((g,r) for g,r in values if name not in request["canonical"] or g==0)
            for name,values in all_exports.items()}
    REPORT["original_reports"]={str(g):ident(packet["reviewed-controls/"+p["acceptance_report"]["path"].removeprefix(BASE)])
                                for g,p in zip(GROUPS,request["groups"])}
    return chosen


def native_transcript(packet,request,graph,gh,setup,lean_bin,chosen):
    result=parse(packet["native-result/result.json"])
    need(result["schema"]=="e107-root-group-reuse-receipt-v1" and result["complete"] is True
         and result["status"]=="NATIVE_REGISTERED_H2_ACCEPTED" and result["failure"] is None
         and result["registered_H2_native_proved"] is True and result["github"]==gh,
         "native gate incomplete or failed")
    need(result["reused_imports_freshly_kernel_replayed"] is False and result["upstream_official_checked"] is False
         and result["publication_performed"] is False,"native scope boundary changed")
    need(result["exact_type_examples"]==6 and result["ordered_axiom_reports"]==6 and result["fresh_modules"]==6,
         "wrong literal or native inventory")
    prefix="native-result/provenance/"
    need(packet[prefix+"root-group-check.py"]==packet["reviewed-controls/root-group-check.py"]
         and packet[prefix+"reviewed-request.json"]==packet["reviewed-controls/request.json"],"native controls differ")
    derived=parse(packet[prefix+"request.json"])
    expected=json.loads(json.dumps(request)); expected["runtime_setup"]["report"]={"path":"_run/runtime-setup/receipt.json",**ident(packet["runtime-setup/receipt.json"])}
    need(derived==expected,"derived request changes more than actual setup receipt")
    derivation=parse(packet[prefix+"derivation.json"])
    need(derivation["changed_json_paths"]==[["runtime_setup","report"]] and derivation["before"] is None
         and derivation["after"]==expected["runtime_setup"]["report"],"request derivation record differs")
    for k,path in [("request",prefix+"request.json"),("reviewed_request",prefix+"reviewed-request.json"),("verifier",prefix+"root-group-check.py")]:
        pin(packet[path],result["controls"][k],"native provenance "+k)
    need(result["runtime"]==request["runtime"] and result["rebuild_required"]==[],"native runtime or coherence differs")
    need(set(result["reused_modules"])==set(chosen) and set(result["new_modules"])==set(MODULES),"native module names differ")
    build="native-result/native/build/"
    for module,row in graph.items():
        path=build+module.replace(".","/")+".lean"
        pin(packet[path],row,"actual exact Lean source "+module)
        need(re.findall(r"^import ([^\s]+)\s*$",packet[path].decode(),re.M)==row["imports"],"actual source import differs")
    audit=packet[build+MODULES[-1]+".lean"].decode(); lines=audit.splitlines()
    literal_types=[" → ".join([ROOT+".H"+str(i) for i in [1,2,3,4]]+[TARGET])]+[ROOT+".H"+str(i) for i in [1,2,3,4]]+[TARGET]
    expected_examples=["example : "+typ+" := "+term for typ,term in zip(literal_types,TERMS)]
    need([l for l in lines if l.startswith("example : ")]==expected_examples,"literal Q1/Q2/root contract differs")
    expected_messages=[(i,line) for i,line in enumerate(lines,1) if line.startswith(("#check ","#print axioms "))]
    need(len(expected_messages)==12,"wrong source diagnostics inventory")
    commands=result["commands"];need(len(commands)==12,"missing strict compiler/kernel command")
    all_axioms=[]
    for index,module in enumerate(MODULES):
        info=result["new_modules"][module]
        need(info["fresh_candidate_replay"] is True,"module was not freshly replayed")
        pin(packet[build+module+".lean"],info["source"],"fresh source")
        loader(info["objects"],module)
        for offset,kind in enumerate(["compiler","kernel"]):
            c=commands[2*index+offset];label=module+"-"+kind
            argv=([lean_bin+"/lean",*FLAGS,"-o",module+".olean",module+".lean"] if kind=="compiler" else
                  [lean_bin+"/leanchecker","-v",module])
            need(c["label"]==label and c["argv"]==argv and c["executed_argv"]==["timeout","--kill-after=30s","1800s"]+argv
                 and c["exit_code"]==0 and c["cwd"].endswith("/root-group-bundle/native-result/native/build")
                 and math.isfinite(c["seconds"]) and c["seconds"]>=0,"native command mismatch: "+label)
            need(parse(packet["native-result/raw/"+label+".json"])==c,"standalone command receipt differs")
            stdout=packet["native-result/raw/"+label+".stdout"];stderr=packet["native-result/raw/"+label+".stderr"]
            pin(stdout,c["stdout"],label+"stdout");pin(stderr,c["stderr"],label+"stderr");need(stderr==b"","native stderr nonempty")
            if kind=="kernel": need(stdout.decode().strip()=="replaying "+module,"wrong fresh kernel replay marker")
            elif module!=MODULES[-1]: need(stdout==b"","fresh closure emitted diagnostics")
            else:
                messages=[parse(x) for x in stdout.splitlines() if x.strip()]
                need(len(messages)==12,"missing literal audit information messages")
                for msg,(line_no,line) in zip(messages,expected_messages):
                    need(msg["severity"]=="information" and PurePosixPath(msg["fileName"]).name==MODULES[-1]+".lean"
                         and msg["pos"]=={"line":line_no,"column":0},"audit source position differs")
                    data=msg["data"].strip()
                    if line.startswith("#check "):
                        name=line[len("#check "):];need(data.startswith(name+" :"),"wrong named type check")
                    else:
                        name=line[len("#print axioms "):]
                        m=re.fullmatch(r"'([^']+)'\s+(?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",data)
                        need(m is not None and m.group(1)==name,"wrong named axiom report")
                        axs=[x.strip() for x in (m.group(2) or "").split(",") if x.strip()]
                        need(set(axs)<=ALLOWED and len(axs)==len(set(axs)),"nonstandard or duplicate axiom")
                        all_axioms.append({"name":name,"axioms":axs,"message":msg})
        need(info["axiom_reports"]==(all_axioms if module==MODULES[-1] else []),"reported axiom sequence differs")
    need([r["name"] for r in all_axioms]==TERMS,"public axiom order differs")
    for name,(group,row) in chosen.items():
        actual=result["reused_modules"][name]
        family={n:{k:o[k] for k in ["bytes","sha256","git_blob"]} for n,o in row["objects"].items()}
        need(actual["source"]==row["source"] and actual["objects"]==family and actual["group"]==group
             and actual["fresh_replay"] is False,"selected reused prefix differs")
    need(result["canonical_cohort"]["group"]==0 and result["canonical_cohort"]["origin_binding"]=={
         "archive_sha256":request["groups"][0]["artifact"]["sha256"],"summary_sha256":request["groups"][0]["receipt"]["sha256"]},
         "canonical original cohort differs")
    need(parse(packet["gate.stdout"])=={"complete":True,"status":"NATIVE_REGISTERED_H2_ACCEPTED","failure":None}
         and packet["gate.stderr"]==b"","actual driver terminal streams differ")
    REPORT["native_transcript"]={"commands":12,"strict_compilations":6,"fresh_kernel_replays":6,
        "reused_modules":69,"literal_contracts":6,"named_axiom_reports":all_axioms,
        "source_payloads":75,"result":ident(packet["native-result/result.json"]),
        "q1_exact":ROOT+".H1","q2_exact":ROOT+".H2","registered_h2":TARGET,
        "command_seconds_sum":sum(c["seconds"] for c in commands)}
    return result


def failed_prefix(packet, request, graph, gh, terminal):
    """Authenticate only actually retained failure evidence, never a proof result."""
    observation={"native_result_present":terminal is not None,"commands":[],
                 "bootstrap_complete":False,"native_acceptance":False}
    if "runtime-setup/receipt.json" in packet:
        setup=parse(packet["runtime-setup/receipt.json"])
        if setup.get("complete") is True:
            setup,lean_bin,_=runtime(packet,request,gh)
            observation["bootstrap_complete"]=True
        else:
            observation["bootstrap_failure"]=setup.get("failure")
            lean_bin=None
    else:lean_bin=None
    if terminal is not None:
        need(terminal.get("complete") is not True,"failed prefix contains claimed complete native result")
        need(terminal.get("schema")=="e107-root-group-reuse-receipt-v1","wrong failed native receipt schema")
        observation["native_status"]=terminal.get("status")
        observation["native_failure"]=terminal.get("failure")
        commands=terminal.get("commands",[])
        need(len(commands)<=12,"failed prefix exceeds fixed native command sequence")
        if commands:
            need(lean_bin is not None,"proof commands without successful pinned runtime")
            need(terminal["github"]==gh and terminal["runtime"]==request["runtime"]
                 and terminal["upstream_official_checked"] is False and terminal["publication_performed"] is False,
                 "failed native result belongs to another runtime or run")
            prefix="native-result/provenance/"
            need(packet[prefix+"root-group-check.py"]==packet["reviewed-controls/root-group-check.py"]
                 and packet[prefix+"reviewed-request.json"]==packet["reviewed-controls/request.json"],
                 "failed native provenance differs from executing controls")
            derived=parse(packet[prefix+"request.json"])
            expected=json.loads(json.dumps(request))
            expected["runtime_setup"]["report"]={"path":"_run/runtime-setup/receipt.json",**ident(packet["runtime-setup/receipt.json"])}
            need(derived==expected,"failed derived request changed more than its same-run receipt")
            derivation=parse(packet[prefix+"derivation.json"])
            need(derivation["changed_json_paths"]==[["runtime_setup","report"]] and derivation["before"] is None
                 and derivation["after"]==expected["runtime_setup"]["report"],"failed request derivation differs")
            for k,path in [("request",prefix+"request.json"),("reviewed_request",prefix+"reviewed-request.json"),("verifier",prefix+"root-group-check.py")]:
                pin(packet[path],terminal["controls"][k],"failed native provenance "+k)
        for i,c in enumerate(commands):
            module=MODULES[i//2];kind="compiler" if i%2==0 else "kernel";label=module+"-"+kind
            argv=([lean_bin+"/lean",*FLAGS,"-o",module+".olean",module+".lean"] if kind=="compiler" else
                  [lean_bin+"/leanchecker","-v",module])
            need(c["label"]==label and c["argv"]==argv and c["executed_argv"]==["timeout","--kill-after=30s","1800s"]+argv
                 and c["cwd"].endswith("/root-group-bundle/native-result/native/build")
                 and isinstance(c["exit_code"],int) and math.isfinite(c["seconds"]) and c["seconds"]>=0,
                 "failed native command binding differs")
            need(i==len(commands)-1 or c["exit_code"]==0,"commands continued after a failure")
            need(parse(packet["native-result/raw/"+label+".json"])==c,"failed raw command receipt differs")
            stdout=packet["native-result/raw/"+label+".stdout"];stderr=packet["native-result/raw/"+label+".stderr"]
            pin(stdout,c["stdout"],label+" stdout");pin(stderr,c["stderr"],label+" stderr")
            pin(packet["native-result/native/build/"+module+".lean"],graph[module],"failed command exact source")
            observation["commands"].append({"label":label,"exit_code":c["exit_code"],"seconds":c["seconds"],
                "stdout":ident(stdout),"stderr":ident(stderr),"stdout_excerpt":stdout[:12000].decode(errors="replace"),
                "stderr_excerpt":stderr[:12000].decode(errors="replace")})
        if "gate.stdout" in packet:
            observed=parse(packet["gate.stdout"])
            need(observed=={k:terminal[k] for k in ["complete","status","failure"]},"failed gate terminal stream differs")
    REPORT["failed_prefix"]=observation


def active_full_files(outer):
    """Select only the exact workflow upload root; retain every historical member."""
    inventory=zip_inventory(outer)
    required={"native-result/result.json","file-index.json","context/run.json"}
    need(required<=set(inventory) and all(not inventory[n].is_dir() for n in required),
         "exact active top-level result/index/context anchors missing")
    files={name:info for name,info in inventory.items() if not info.is_dir()}
    return inventory,files


def checked_full_index(files, index):
    indexed={r["path"]:r for r in index}
    need(len(indexed)==len(index) and set(files)==set(indexed)|{"file-index.json"},
         "full file-index closure differs")
    return indexed


def full_payloads(args, meta, packet, manifest, request, graph, result, chosen):
    if args.full_zip:
        with args.full_zip.open("rb") as f: got,_=stream_identity(f,args.full_zip.stat().st_size)
        need(got["bytes"]==meta["size_in_bytes"] and got["sha256"]==meta["digest"][7:],"full local ZIP API digest differs")
        handle=args.full_zip
    else:
        helper=args.range_helper.read_bytes()
        need(hashlib.sha256(helper).hexdigest()==args.range_helper_sha256==RANGE_HELPER_SHA,"remote reader source pin differs")
        spec=importlib.util.spec_from_file_location("reviewed_remote_zip",args.range_helper)
        module=importlib.util.module_from_spec(spec);spec.loader.exec_module(module)
        url=args.full_url_file.read_text().strip()
        handle=module.VerifiedRemoteFile(url,meta["size_in_bytes"],meta["digest"][7:])
        REPORT["streaming_reader"]={"source":ident(helper),"mode":"BOUNDED_RANGE_READ_AFTER_WHOLE_ZIP_DIGEST"}
    serializer=args.serializer_source.read_bytes()
    need(ident(serializer)["sha256"]==SERIALIZER_SHA and ident(serializer)["git_blob"]==SERIALIZER_BLOB,
         "official native serializer source pin differs")
    with zipfile.ZipFile(handle) as outer:
        inventory,files=active_full_files(outer)
        prefix=""
        index=parse(packet["file-index.json"]); indexed=checked_full_index(files,index)
        facts={};headers={}
        for name,info in files.items():
            with outer.open(info) as stream: fact,header=stream_identity(stream,info.file_size)
            facts[name]=fact;headers[name]=header
            if name in indexed:
                need(fact["bytes"]==indexed[name]["bytes"] and fact["sha256"]==indexed[name]["sha256"],"full member hash differs: "+name)
            if name in packet: need(fact==ident(packet[name]),"full and compact member differ")
        excluded={r["path"]:r for r in manifest["excluded_binary_members"]}
        need(set(excluded)==set(files)-set(packet),"compact exclusion inventory differs")
        need(all(files[n].file_size==r["bytes"] and r["retained_in_full_artifact"] is True for n,r in excluded.items()),
             "excluded binary size inventory differs")
        build="native-result/native/build/"; native_count=0
        for module in graph:
            rec=(result["new_modules"] if module in MODULES else result["reused_modules"])[module]
            folder=build+module.replace(".","/").rsplit("/",1)[0]+"/" if "." in module else build
            stem=module.rsplit(".",1)[-1]
            actual={n[len(folder):] for n in files if n.startswith(folder) and "/" not in n[len(folder):]
                    and n[len(folder):].startswith(stem+".olean")}
            need(actual==set(rec["objects"]),"full native family extras/missing")
            need(not any(folder+stem+s in files for s in [".ir",".ir.sig",".ir.hash",".ir.sig.hash"]),"unexpected adjacent runtime IR")
            for basename,obj in rec["objects"].items():
                name=folder+basename;need(facts[name]==obj,"actual native object bytes differ")
                if not basename.endswith(".hash"): native_header(headers[name],facts[name]["bytes"]);native_count+=1
        original_records={};all_exports={}
        for p in request["groups"]:
            group=p["group"];a=p["artifact"];name=f"originals/group{group}/artifact.zip"
            need(facts[name]["bytes"]==a["bytes"] and facts[name]["sha256"]==a["sha256"],"whole original ZIP digest differs")
            # One original ZIP at a time; every inner member is CRC-tested, no extraction.
            raw=outer.read(prefix+name)
            with zipfile.ZipFile(io.BytesIO(raw)) as inner:
                members=zip_inventory(inner);need(inner.testzip() is None,"original nested ZIP CRC failure")
                receipt_raw=inner.read(p["receipt"]["member"]);pin(receipt_raw,p["receipt"],"actual original summary")
                summary=parse(receipt_raw);original_records[group]=summary
                need(summary["runtime"]==p["receipt_runtime"],"actual original runtime differs")
                for row in p["exports"]:
                    rec=summary
                    for key in row["record_pointer"]:rec=rec[key]
                    src=row["source"];need("member" in src,"unexpected external original source descriptor")
                    data=inner.read(src["member"]);pin(data,src,"original exactsource")
                    need(rec["source"]=={k:src[k] for k in ["bytes","sha256","git_blob"]},"original source record differs")
                    pin(data,graph[row["module"]],"original source against independent graph")
                    need(re.findall(r"^import ([^\s]+)\s*$",data.decode(),re.M)==row["imports"]==graph[row["module"]]["imports"],
                         "original actual source imports differ")
                    family={n:{k:o[k] for k in ["bytes","sha256","git_blob"]} for n,o in row["objects"].items()}
                    need(rec["objects"]==family,"original family record differs")
                    loader(family,row["module"])
                    stem=row["module"].rsplit(".",1)[-1];primary=stem+".olean"
                    family_dir=PurePosixPath(row["objects"][primary]["member"]).parent
                    actual_family={n for n in members if PurePosixPath(n).parent==family_dir and PurePosixPath(n).name.startswith(primary)}
                    need(actual_family=={obj["member"] for obj in row["objects"].values()},
                         "original object family has extra or missing members")
                    need(not any(str(family_dir/(stem+s)) in members for s in [".ir",".ir.sig",".ir.hash",".ir.sig.hash"]),
                         "original native family has unreviewed adjacent IR")
                    for basename,obj in row["objects"].items():
                        need(PurePosixPath(obj["member"]).name==basename,"original native member basename differs")
                        data=inner.read(obj["member"]);pin(data,obj,"original native object")
                        if not basename.endswith(".hash"):native_header(data[:96],len(data))
                    all_exports.setdefault(row["module"],[]).append((group,row,rec))
            del raw
        for module,(group,row) in chosen.items():
            records=[rec for g,r,rec in all_exports[module] if g==group]
            need(len(records)==1,"ambiguous selected original module")
            rec=records[0]
            if module in request["canonical"]:continue
            need(rec["complete"] is True and all(rec[k]["exit_code"]==0 and rec[k]["completed"] is True for k in ["compiler","kernel"]),
                 "selected original compilation/replay not accepted")
            need(set(rec["imports"])==set(graph[module]["imports"]),"selected original import inventory differs")
            for dep,binding in rec["imports"].items():
                target=result["reused_modules"][dep]["objects"]
                need(loader(binding["objects"],dep)==loader(target,dep),"original direct import loader family mismatch")
        summary=original_records[0];stock=summary["stock"]["root"]
        need(stock["accepted"] is True and stock["verdict"]["ok"] is True and stock["verdict"]["verdict"]=="accepted"
             and stock["command"]["completed"] is True and stock["command"]["exit_code"]==0,"original canonical stock cohort unaccepted")
        for name,canonical in request["canonical"].items():
            native=summary["native_canonical_inputs"][name];original=stock["modules"][name]
            need(native["source"]==original["source"]==canonical and native["objects"]==original["objects"]==result["reused_modules"][name]["objects"],
                 "canonical source/object cohort differs")
        REPORT["full_artifact"]={"id":meta["id"],"bytes":meta["size_in_bytes"],"sha256":meta["digest"][7:],
            "members":len(inventory),"files":len(files),"native_object_payloads":native_count,
            "original_zips":11,"all_outer_payload_hashes_and_crc_verified":True,"nested_zip_crc_verified":True,
            "serializer_source":ident(serializer)}
        REPORT["full_binary_payloads_authenticated"]=True;REPORT["original_zip_bytes_authenticated"]=True
    if hasattr(handle,"close"):handle.close()


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    for name in ["text-zip","run-json","jobs-json","artifacts-json","repo","output"]:
        parser.add_argument("--"+name,type=Path,required=True)
    parser.add_argument("--job-log",type=Path)
    parser.add_argument("--full-zip",type=Path)
    parser.add_argument("--full-url-file",type=Path)
    parser.add_argument("--range-helper",type=Path)
    parser.add_argument("--range-helper-sha256")
    parser.add_argument("--serializer-source",type=Path)
    parser.add_argument("--require-pass",action="store_true")
    args=parser.parse_args()
    if args.output.exists():raise SystemExit("Refusing to overwrite an existing authentication receipt")
    code=1
    try:
        need(not(args.full_zip and args.full_url_file),"choose one full artifact source")
        need(not args.full_url_file or (args.range_helper and args.range_helper_sha256),"unreviewed streaming helper")
        need(not(args.full_zip or args.full_url_file) or args.serializer_source,"native serializer source required")
        run,job,artifacts=actual_metadata(args)
        packet,manifest=read_compact(args,artifacts["text"])
        request,graph,gh=controls(args,packet)
        REPORT["retained_terminal_result"] = ident(packet.get("native-result/result.json",b""))
        terminal=parse(packet["native-result/result.json"]) if "native-result/result.json" in packet else None
        if run["conclusion"]!="success" or job["conclusion"]!="success" or not terminal or terminal.get("complete") is not True:
            failed_prefix(packet,request,graph,gh,terminal)
            REPORT["status"]="AUTHENTICATED_SOURCE_BOUND_FAILED_PREFIX"
            REPORT["observed_native_status"]=None if not terminal else terminal.get("status")
            REPORT["observed_native_failure"]=None if not terminal else terminal.get("failure")
            REPORT["complete"]=True
            code=2 if args.require_pass else 0
        else:
            required_steps=[
                "Execute the pinned official runtime bootstrap","Authenticate the original closure then compile and replay all six new modules",
                "Retain compact text evidence","Retain complete original artifacts and genuine native outputs"]
            selected=[s for s in job["steps"] if s["name"] in required_steps]
            need(len(selected)==4 and {s["name"] for s in selected}==set(required_steps)
                 and all(s["conclusion"]=="success" for s in selected),"required hosted step absent or failed")
            setup,lean_bin,formal=runtime(packet,request,gh)
            chosen=original_reports(packet,request)
            result=native_transcript(packet,request,graph,gh,setup,lean_bin,chosen)
            REPORT["status"]="AUTHENTICATED_SOURCE_BOUND_NATIVE_TRANSCRIPT"
            if args.full_zip or args.full_url_file:
                full_payloads(args,artifacts["full"],packet,manifest,request,graph,result,chosen)
                REPORT["status"]="AUTHENTICATED_FULL_NATIVE_Q1_Q2_AND_REGISTERED_H2"
            REPORT["complete"]=True;code=0
        REPORT["acceptance_boundary"]=("Full source-bound hosted transcript plus complete outer/nested archive payloads authenticated; standard Mathlib/Lean runtime remains a pinned trusted boundary. No upstream stock acceptance inferred."
            if REPORT["full_binary_payloads_authenticated"] else
            "Compact source-bound hosted transcript only. Native binaries and original ZIP payloads excluded from this read were NOT independently authenticated. No upstream stock acceptance inferred.")
    except Exception as error:
        REPORT["failure"]=str(error);REPORT["complete"]=False;REPORT["status"]="REJECTED_OR_INCOMPLETE"
    finally:
        REPORT["authenticator"]=ident(Path(__file__).read_bytes())
        args.output.parent.mkdir(parents=True,exist_ok=True)
        with args.output.open("x") as stream:json.dump(REPORT,stream,indent=2,sort_keys=True);stream.write("\n")
    print(json.dumps({k:REPORT[k] for k in ["complete","status","failure","checks","full_binary_payloads_authenticated"]},sort_keys=True))
    return code


if __name__=="__main__":raise SystemExit(main())
