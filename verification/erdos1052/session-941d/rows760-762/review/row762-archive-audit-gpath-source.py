#!/usr/bin/env python3
"""Authenticate the recorded row762 archive as data; never run Lean or archive code."""
import hashlib, io, json, re, stat, tarfile, zipfile
from pathlib import Path, PurePosixPath

def need(ok, message):
    if not ok:
        raise RuntimeError(message)

def sha(raw):
    return hashlib.sha256(raw).hexdigest()

def binding(raw):
    return {"bytes": len(raw), "sha256": sha(raw),
            "git_blob": hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()}

def safe(name):
    p=PurePosixPath(name)
    need(not p.is_absolute() and ".." not in p.parts and "\\" not in name
         and str(p)==name.rstrip("/") and name not in ("", "."), "Unsafe member "+name)

def run(zip_path, config):
    c=config
    raw=zip_path.read_bytes()
    need(len(raw)==c["artifact_bytes"] and sha(raw)==c["artifact_sha256"], "Outer artifact binding")
    z=zipfile.ZipFile(io.BytesIO(raw))
    names=z.namelist()
    need(len(names)==len(set(names))==c["zip_members"], "Outer ZIP membership")
    for item in z.infolist():
        safe(item.filename)
        need(not item.flag_bits & 1, "Encrypted ZIP entry")
        mode=(item.external_attr >> 16) & 0xffff
        need(not stat.S_ISLNK(mode), "ZIP symlink")
        need(item.file_size<=64*1024*1024, "Unexpected large ZIP member")
    archive=z.read(c["archive_name"])
    need(binding(archive)==c["archive"], "Complete archive binding")
    need(z.read("row-work/evidence-export-"+Path(c["archive_name"]).name)==archive,
         "Exported archive differs")
    t=tarfile.open(fileobj=io.BytesIO(archive),mode="r:gz")
    members={}
    for member in t.getmembers():
        safe(member.name)
        need(member.name not in members and (member.isfile() or member.isdir()), "Unsafe/duplicate tar member")
        need(member.size<=64*1024*1024,"Unexpected large tar member")
        members[member.name]=member
    def read(name):
        need(name in members and members[name].isfile(),"Missing ordinary archive file "+name)
        return t.extractfile(members[name]).read()
    def obj(name):
        return json.loads(read(name))
    def index(prefix):
        indexed={}
        for line in read(prefix+"/SHA256SUMS").decode().splitlines():
            digest,path=line.split("  ",1)
            safe(path)
            need(path not in indexed and re.fullmatch("[0-9a-f]{64}",digest),"Checksum syntax/duplicate")
            need(sha(read(prefix+"/"+path))==digest,"Checksum mismatch "+path)
            indexed[path]=digest
        actual={name[len(prefix)+1:] for name,m in members.items()
                if name.startswith(prefix+"/") and m.isfile() and name.rsplit("/",1)[-1]!="SHA256SUMS"}
        need(set(indexed)==actual,"Incomplete checksum coverage")
        return len(actual)
    verification_files=index("verification")
    generation_files=index("generation")
    result=obj("verification/result.json")
    commands=obj("verification/commands.json")
    manifest=obj("verification/source-manifest.json")
    cfg=c["cfg"]
    need(result["status"]=="passed" and result["source_commit"]==c["source_commit"],"Result identity/verdict")
    need(result["session_id"]==c["session_id"] and result["claim_commit"]=="15f773d1f87486078eec33cbef1b1bdee9593c0a","Claim/session identity")
    need(result["stock_checker_verdict"] is None and result["upstream_publication"] is None,"Scope widened")
    need(result["scope"]==cfg["scope"]==manifest["scope"],"Scope mismatch")
    need(result["commands_total"]==result["commands_passed"]==len(commands)==153,"Command count")
    for name,expected in [("result.json",c["result_sha256"]),("commands.json",c["commands_sha256"])]:
        need(sha(read("verification/"+name))==expected,"Independent Git receipt digest "+name)
    for entry in c["git_receipt_entries"]:
        value=archive if entry["name"].endswith(".tar.gz") else read("verification/"+entry["name"])
        b=binding(value)
        need(b["bytes"]==entry["bytes"] and b["git_blob"]==entry["git_blob"],"Independent Git blob "+entry["name"])
        if not entry["name"].endswith(".tar.gz"):
            need(z.read("row-work/evidence-export-"+entry["name"])==value,"Outer export differs")
    need(sha(read("verification/source-manifest.json"))==result["source_manifest_sha256"],"Manifest SHA")
    need(read("verification/source-manifest.json")==read("frozen-source-manifest.json"),"Frozen manifest differs")
    need(manifest["source_commit"]==c["source_commit"] and manifest["original_source_commit"]=="61fa3e91347285df3e135ed9ecc204f34b9a0f56","Manifest provenance")
    need(manifest["contract_module"]=="lemmas.E1052Session941d.Row762.Literal","Literal module")
    prefix="lemmas.E1052Session941d.Row762"
    module_names=[x["module"] for x in cfg["inputs"] if "module" in x]
    module_names += [prefix+".Cursors"]+[prefix+".Segment"+str(i).zfill(2) for i in range(69)]+[prefix+".Final",prefix+".Literal"]
    need([x["module"] for x in manifest["sources"]]==module_names and len(module_names)==75,"Exact module coverage/order")
    need(manifest["inputs"]==[{k:cfg["inputs"][3]["project_path"] if k=="path" else cfg["inputs"][3][k]
                              for k in ("path","bytes","sha256","git_blob")}],"Original nonmodule input")
    targets=cfg["helper_axiom_targets"]+["E1052Session941d.Row762."+n for n in ("initial","cutoff_exact")]
    targets += ["E1052Session941d.Row762.segment"+str(i).zfill(2) for i in range(69)]
    targets += ["E1052Session941d.Row762."+n for n in ("residual_closed","position","accepted","closed")]
    targets += cfg["extra_axiom_targets"]
    need(manifest["axiom_targets"]==targets and len(targets)==len(set(targets))==95,"Exact named axiom targets")
    need(result["sources_before"]==result["sources_after"]==result["snapshot_sources_after"],"Source snapshot changed")
    for entry in manifest["sources"]+manifest["inputs"]:
        need(binding(read("verification/project/"+entry["path"]))=={k:entry[k] for k in ("bytes","sha256","git_blob")},"Source binding "+entry["path"])
    for spec in cfg["inputs"][:3]+[cfg["literal"]]:
        path=spec.get("project_path",spec["repository_path"])
        need(binding(read("verification/project/"+path))=={k:spec[k] for k in ("bytes","sha256","git_blob")},"Static source pin")
    object_paths={x["path"] for x in result["objects"]}
    need(object_paths=={m.replace(".","/")+".olean" for m in module_names}|{"VerificationAxiomAudit.olean"},"Exact object set")
    for entry in result["objects"]:
        data=read("verification/project/"+entry["path"])
        need((len(data),sha(data))==(entry["bytes"],entry["sha256"]),"Compiled object binding")
    need(sha(read("verification/verify.py"))==result["runner_sha256"]=="d682b25a76b18663b2508a4cb075140beb35c8e5d0fb87ce702e6252a02ed044","Exact accepted verifier")
    runtime=obj("verification/runtime-manifest.json")
    prep=json.loads(z.read("runtime-evidence/result.json"))
    need(sha(read("verification/runtime-manifest.json"))==result["runtime_manifest_sha256"]==prep["runtime_manifest_sha256"]=="e857639b0d4e3742f3d0c468d56d5a6fa85d58728241e1f41a3852c203d5d66a","Runtime manifest")
    release="890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235"
    compiler="819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
    binaries={"bin/lean":"e8baaa71855a616dc351028f3ad2200051b0671f423a1696a100e809302d5550","bin/leanchecker":"84bc3e7cd6efa5bfecd1e7c37571fed9428fb2b3e16da0ddf62f2163573486d0"}
    need(runtime["schema_version"]==1 and runtime["toolchain"]=="leanprover/lean4:v4.33.1" and runtime["compiler_commit"]==compiler and runtime["release_sha256"]==release,"Runtime pins")
    catalog={e["path"]:e for e in runtime["files"]}
    need(len(catalog)==len(runtime["files"])==17505,"Runtime file coverage")
    for path,digest in binaries.items():
        need(catalog[path]["sha256"]==digest,"Runtime binary pin")
    need("lib/lean/Init.olean" in catalog,"Genuine Init missing")
    total=sum(e["bytes"] for e in runtime["files"] if e["kind"]=="file")
    need(total==3037354159,"Runtime regular byte total")
    generation=obj("generation/result.json")
    for check in (result["runtime_before"],result["runtime_after"],generation["runtime"]):
        need(check["status"]=="passed" and check["files_and_symlinks"]==17505 and check["regular_file_bytes"]==total and check["binary_sha256"]==binaries and check["compiler_commit"]==compiler and check["release_sha256"]==release,"Runtime before/after check")
    need(prep["status"]=="prepared" and prep["release"]["bytes"]==570405234 and prep["release"]["sha256"]==release,"Prepared runtime result")
    runtime_commands=json.loads(z.read("runtime-evidence/commands.json"))
    need(len(runtime_commands)==3,"Preparation command count")
    for command in runtime_commands:
        need(command["exit_code"]==0,"Preparation exit")
        for stream in ("stdout","stderr"):
            need(sha(z.read("runtime-evidence/"+command[stream]))==command[stream+"_sha256"],"Preparation raw binding")
    version="Lean (version 4.33.1, x86_64-unknown-linux-gnu, commit "+compiler+", Release)"
    need(prep["compiler_version"]==result["compiler_version"]==version,"Exact compiler")
    need(z.read("runtime-evidence/version.stdout").decode().strip()==version and z.read("runtime-evidence/version.stderr")==b"","Preparation version streams")
    runtime_root=result["toolchain_root"]
    project="/home/runner/work/_temp/verification-evidence/project"
    strict=[runtime_root+"/bin/lean","--trust=0","-j1","-DElab.async=false","-DwarningAsError=true","-M3500"]
    expected=[("compiler-version",[runtime_root+"/bin/lean","--version"],30)]
    for entry in manifest["sources"]:
        path=entry["path"]
        expected += [("compile-"+entry["module"],strict+["-o",path[:-5]+".olean",path],300),
                     ("kernel-"+entry["module"],[runtime_root+"/bin/leanchecker","--verbose",entry["module"]],300)]
    expected += [("compile-axiom-audit",strict+["-o","VerificationAxiomAudit.olean","VerificationAxiomAudit.lean"],300),
                 ("kernel-axiom-audit",[runtime_root+"/bin/leanchecker","--verbose","VerificationAxiomAudit"],300)]
    environment={"PATH":runtime_root+"/bin:/usr/bin:/bin","LEAN_PATH":project,"LANG":"C.UTF-8","LC_ALL":"C.UTF-8","TMPDIR":"/home/runner/work/_temp/verification-evidence/tmp"}
    def streams(command,prefix,index):
        need(command["index"]==index and command["status"]=="passed" and command["exit_code"]==0 and command["failure_reason"] is None,"Command exit")
        need(command["rss_limit_mib"]==3500 and command["rss_sampling_seconds"]==0.2,"RSS settings")
        values={}
        for key in ("stdout","stderr","resources"):
            e=command[key];values[key]=read(prefix+"/"+e["path"])
            need((len(values[key]),sha(values[key]))==(e["bytes"],e["sha256"]),"Raw stream binding")
        samples=[json.loads(line) for line in values["resources"].splitlines()]
        need(samples and all(x["rss_bytes"]>=0 for x in samples),"RSS samples missing")
        need(max(x["rss_bytes"] for x in samples)==command["peak_sampled_group_rss_bytes"]<=3500*1024*1024,"RSS sample peak/limit")
        need(0<=command["elapsed_seconds"]<=command["timeout_seconds"]+1,"Wall clock bound")
        return values
    audit_text=None
    for i,(command,want) in enumerate(zip(commands,expected)):
        need((command["label"],command["argv"],command["timeout_seconds"])==want,"Exact command order/flags")
        need(command["cwd"]==project and command["environment"]==environment,"Isolated verification environment")
        values=streams(command,"verification",i)
        need(values["stderr"]==b"","Verification diagnostic")
        if command["label"].startswith("compile-"):
            if command["label"]=="compile-axiom-audit":
                audit_text=values["stdout"].decode()
            else:
                need(values["stdout"]==b"","Strict proof diagnostics")
        elif command["label"].startswith("kernel-"):
            need(values["stdout"].decode().strip()=="replaying "+command["argv"][2],"Normal kernel marker")
        else:
            need(values["stdout"].decode().strip()==version,"Compiler version stream")
    audit_source=("".join("import "+name+"\n" for name in module_names)+"\n"+
                  "".join("#print axioms "+name+"\n" for name in targets)).encode()
    need(read("verification/project/VerificationAxiomAudit.lean")==audit_source,"Axiom audit source")
    need(result["axiom_audit_source"]=={"path":"VerificationAxiomAudit.lean",**binding(audit_source)},"Axiom source binding")
    pattern=re.compile(r"'([^'\n]+)' depends on axioms:\s*\[([^\]]*)\]|'([^'\n]+)' does not depend on any axioms",re.MULTILINE)
    axioms={}
    for match in pattern.finditer(audit_text):
        name=match.group(1) or match.group(3)
        values=[v.strip() for v in (match.group(2) or "").split(",") if v.strip()]
        need(name not in axioms and len(values)==len(set(values)) and set(values)<={"propext","Classical.choice","Quot.sound"},"Axiom report")
        axioms[name]=values
    need(list(axioms)==targets and len(axioms)==95 and "sorryAx" not in audit_text,"Exact axiom report coverage")
    need(result["axiom_reports"]==[{"declaration":name,"axioms":axioms[name]} for name in targets],"Raw/result axiom reports")
    need(generation["status"]=="generated_unverified" and generation["proof_acceptance"] is False and generation["row"]==762 and generation["generator_source_commit"]==c["generator_source_commit"] and generation["segment_count"]==69 and generation["source_modules"]==75,"Generation provenance")
    gc=obj("generation/commands.json")
    need([x["label"] for x in gc]==["generation-compile-"+n for n in module_names[:3]]+["generate-full-cursors","emit-proof-candidates"],"Generation command coverage")
    for i,command in enumerate(gc):
        values=streams(command,"generation",i)
        need(values["stderr"]==b"","Generation stderr")
        if i<3:
            spec=cfg["inputs"][i];path=spec["project_path"]
            need(command["argv"]==strict+["-o",path[:-5]+".olean",path] and command["timeout_seconds"]==300 and values["stdout"]==b"","Generation foundation compile")
        elif i==3:
            need(command["argv"]==strict+["--run","GenerateRow762.lean"] and command["timeout_seconds"]==600,"Generation cursor command")
        else:
            need(command["argv"][2:]==["--cursors","/home/runner/work/_temp/row-work/project/row762-cursors.json","--output","/home/runner/work/_temp/row-work/generated"] and command["timeout_seconds"]==120,"Emitter ABI")
    cursor=z.read("row-work/publication/full-cursors.json")
    need(binding(cursor)==generation["cursor_data"]==c["full_cursors"],"Full cursor binding")
    cursor_data=json.loads(cursor)
    need((cursor_data["row"],cursor_data["w"],cursor_data["position"],cursor_data["e"],cursor_data["mode"],cursor_data["segments"])==(762,21617,716,53,"ordinary",69) and len(cursor_data["cursors"])==70 and cursor_data["cursors"][-1]==[[],0],"Cursor boundary")
    need([{"index":i,"pending":len(x[0])} for i,x in enumerate(cursor_data["cursors"][:-1]) if x[1]==0]==c["zero_code_nonterminal"], "Original pending zero-code cursors differ")
    records=read("generated-source-records.json")
    need(binding(records)["git_blob"]==c["source_records_git_blob"],"Independent candidate record binding")
    rr=json.loads(records)
    want=[{k:e[k] for k in ("path","bytes","sha256","git_blob")} for e in manifest["sources"]+manifest["inputs"]]
    got=[{k:e[k] for k in ("path","bytes","sha256","git_blob")} for e in rr["records"]]
    need(sorted(want,key=lambda x:x["path"])==sorted(got,key=lambda x:x["path"]),"Manifest versus published records")
    origins=obj("source-origins.json")
    need(origins["records"]==rr["records"] and origins["source_commit"]==c["source_commit"] and origins["generator_source_commit"]==c["generator_source_commit"],"Frozen source origins")
    candidate=json.loads(z.read("candidate-publication.json"))
    evidence=json.loads(z.read("evidence-publication.json"))
    for publication,kind,commit in ((candidate,"candidate",c["source_commit"]),(evidence,"evidence",c["evidence_commit"])):
        need(publication["kind"]==kind and publication["row"]==762 and publication["source_commit"]==commit and publication["acceptance"]=="not_inferred","Publication identity/scope")
    for entry in evidence["bindings"]:
        name=entry["repository_path"].rsplit("/",1)[-1]
        b=binding(archive if name.endswith(".tar.gz") else read("verification/"+name))
        need(b=={k:entry[k] for k in b},"Actual evidence publication binding")
    need(c["job"]["conclusion"]=="success" and all(s["conclusion"]=="success" for s in c["job"]["steps"]),"Job completion")
    return {"schema_version":1,"session_id":c["session_id"],"status":"PASS_ARCHIVE_AND_RAW_RECEIPT_AUDIT",
            "row":762,"scope":result["scope"],"source_commit":c["source_commit"],"evidence_commit":c["evidence_commit"],
            "run_id":c["run_id"],"run_attempt":1,"job_id":c["job_id"],"control_commit":c["control_commit"],
            "artifact":{"id":c["artifact_id"],**binding(raw)},"complete_archive":binding(archive),
            "zip_members":len(names),"tar_members":len(members),"verification_checksum_files":verification_files,
            "generation_checksum_files":generation_files,"strict_proof_compiles":75,"axiom_audit_compiles":1,
            "raw_kernel_markers":76,"axiom_reports":95,"objects":76,"verification_commands":153,
            "generation_commands":len(gc),"preparation_commands":len(runtime_commands),"source_inputs":76,
            "peak_sampled_group_rss_bytes":max(x["peak_sampled_group_rss_bytes"] for x in commands),
            "max_command_seconds":max(x["elapsed_seconds"] for x in commands),
            "runtime_manifest_sha256":result["runtime_manifest_sha256"],"runtime_files_and_symlinks":17505,
            "full_cursors":binding(cursor),"extra_axiom_targets":cfg["extra_axiom_targets"],
            "normal_replay_semantics":result["kernel_replay_semantics"],
            "resource_limit_semantics":result["resource_limit_semantics"],
            "stock_checker_verdict":None,"upstream_publication":None,"fresh_transitive_replay_claimed":False,
            "lean_or_kernel_rerun_by_this_audit":False,"original_nonmodule_input":manifest["inputs"][0],
            "audit_helper_origin":"Read-only archive checks adapted from audit_prs Row670 core; strengthened for exact row762 source/command/runtime/publication coverage.",
            "runtime_note":"The recorded runtime was checked before and after the proof; this data-only audit authenticates its manifest and recorded checks, not a new extraction of all runtime binaries."}

if __name__=="__main__":
    import argparse
    p=argparse.ArgumentParser()
    p.add_argument("--zip",required=True,type=Path)
    p.add_argument("--config",required=True,type=Path)
    p.add_argument("--output",required=True,type=Path)
    a=p.parse_args()
    config=json.loads(a.config.read_bytes())
    report=run(a.zip,config)
    report["audit_script"]=binding(Path(__file__).read_bytes())
    report["audit_config"]=binding(a.config.read_bytes())
    a.output.write_text(json.dumps(report,indent=2,sort_keys=True)+"\n")
    print(json.dumps(report,sort_keys=True))
