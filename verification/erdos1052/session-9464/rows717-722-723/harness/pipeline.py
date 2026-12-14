#!/usr/bin/env python3
"""Untrusted full-cursor generation followed by the frozen Row607 proof gate.

Adapted by session9464 from the accepted b74a pipeline at bbe2747430151940b2d69afb0a8ab9116a577c22.
The original verifier and resource policy are unchanged; actual complete-cursor segment counts are bounded.
"""
from __future__ import annotations
import argparse
from datetime import datetime, timezone
import hashlib
import importlib.util
import json
import os
from pathlib import Path, PurePosixPath
import re
import subprocess
import sys
import time

SESSION = "sess-20261214-0558-9464"
CLAIM = "0ca4b287d8c8206ba5a4d4104fc78fab18f0b4b3"
ORIGINAL = "61fa3e91347285df3e135ed9ecc204f34b9a0f56"
VERIFIER_BLOB = "c9f4217694fffe739d449530ba513a704cc8c6be"
ROW_IDS = {717: (3041,13,851,"ordinary"), 722: (13249,382,840,"ordinary"), 723: (7517,24,856,"sixHoles")}
CORE_TARGETS = [
    "H3ResidualF2f3." + name for name in [
        "residual_singleton","child_splice","decode_succ","advance_preserves_residual",
        "compose_segments","decode_of_advance","decode_of_segment_and_residual",
        "run_of_residual","run_of_advance","test_of_residual","test_of_advance"
    ]
] + ["H3SegmentedF2f3." + name for name in
     ["cachedAdvance_eq","checkSegment_sound","checkSegment_preserves_residual"]]

def now():
    return datetime.now(timezone.utc).isoformat()

def require(condition, message):
    if not condition:
        raise RuntimeError(message)

def binding(data):
    return {"bytes":len(data), "sha256":hashlib.sha256(data).hexdigest(),
            "git_blob":hashlib.sha1(b"blob "+str(len(data)).encode()+b"\0"+data).hexdigest()}

def write_json(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(value, indent=2, sort_keys=True)+"\n", encoding="utf-8")

def safe_file(root, rel):
    parts = PurePosixPath(rel)
    require(not parts.is_absolute() and ".." not in parts.parts and str(parts)==rel,
            "Noncanonical relative path")
    path = root.joinpath(*parts.parts)
    require(path.is_file() and not path.is_symlink() and path.resolve().is_relative_to(root),
            "Missing or escaping file: "+rel)
    return path

def authenticate(root, expected):
    raw = safe_file(root, "bundle-manifest.json").read_bytes()
    require(hashlib.sha256(raw).hexdigest()==expected, "Bundle manifest hash mismatch")
    manifest = json.loads(raw)
    require(manifest["session_id"]==SESSION and manifest["claim_commit"]==CLAIM
            and manifest["original_commit"]==ORIGINAL, "Wrong ownership or original commit")
    require({x["packet"] for x in manifest["rows"]}==set(ROW_IDS), "Wrong exact row set")
    seen = set()
    for entry in manifest["files"]:
        require(entry["path"] not in seen, "Duplicate bundle file")
        seen.add(entry["path"])
        actual = binding(safe_file(root, entry["path"]).read_bytes())
        require(all(actual[k]==entry[k] for k in actual), "Changed bundle file: "+entry["path"])
    require(binding(safe_file(root,"harness/verify.py").read_bytes())["git_blob"]==VERIFIER_BLOB,
            "Accepted verifier was modified")
    for row in manifest["rows"]:
        require((row["base"],row["position"],row["actions"],row["mode"])==ROW_IDS[row["packet"]]
                and row["exponent"]==53 and row["fuel"]==32 and row["max_segments"]==256,
                "Changed row or bounded segmentation")
    return manifest, raw

def import_verifier(path):
    spec = importlib.util.spec_from_file_location("accepted_row607_gate", path)
    module = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = module
    spec.loader.exec_module(module)
    return module

def pin_runtime(root, verifier):
    entries=[]
    for path in sorted(root.rglob("*")):
        rel=str(path.relative_to(root))
        if rel in {"runtime-manifest.json","archive.sha256"}:
            continue
        if path.is_symlink():
            entries.append({"path":rel,"kind":"symlink","target":os.readlink(path)})
        elif path.is_file():
            entries.append({"path":rel,"kind":"file","bytes":path.stat().st_size,
                            "sha256":verifier.file_digest(path)})
    manifest={"schema_version":1,"toolchain":verifier.TOOLCHAIN,
              "compiler_commit":verifier.COMPILER_COMMIT,
              "release_url":verifier.RELEASE_URL,"release_sha256":verifier.RELEASE_SHA256,
              "files":entries}
    path=root/"runtime-manifest.json"
    write_json(path,manifest)
    verifier.check_runtime(root,manifest)
    return path,verifier.file_digest(path)

def stage(root, source, target):
    data=safe_file(root,source).read_bytes()
    target.parent.mkdir(parents=True,exist_ok=True)
    target.write_bytes(data)
    return data

def make_proof_manifest(bundle, manifest, row, candidate, input_commit):
    packet=row["packet"]
    namespace=f"E1052Session9464.Row{packet}"
    prefix=f"lemmas/E1052Session9464/Row{packet}"
    generated=json.loads((candidate/f"row{packet}-generated-manifest.json").read_bytes())
    segment_count=generated["segments"]
    require(type(segment_count) is int
            and (row["actions"]+31)//32 <= segment_count <= row["max_segments"],
            "Actual complete-cursor segment count outside the fixed bound")
    require(generated["original_manifest_index"]==packet
            and generated["original_position"]==row["position"]
            and generated["exact_actions"]==row["actions"]
            and generated["segment_fuel"]==32 and generated["max_segments"]==row["max_segments"]
            and generated["original_source_sha256"]==row["original_sha256"],
            "Emitter row metadata mismatch")
    expected=[prefix+"/Cursors.lean"]+[prefix+f"/Segment{i:02}.lean" for i in range(segment_count)]+[prefix+"/Final.lean"]
    require([x["path"] for x in generated["files"]]==expected, "Unexpected emitted proof module set/order")
    sources=[]
    for dep in manifest["dependencies"]:
        path=dep["module"].replace(".","/")+".lean"
        raw=stage(bundle,dep["bundle_path"],candidate/path)
        sources.append({"path":path,"module":dep["module"],**binding(raw)})
    for entry in generated["files"]:
        raw=safe_file(candidate,entry["path"]).read_bytes()
        require(binding(raw)["sha256"]==entry["sha256"], "Emitted source changed")
        sources.append({"path":entry["path"],"module":entry["path"][:-5].replace("/","."),**binding(raw)})
    guard_path=f"review/Row{packet}Contract.lean"
    raw=stage(bundle,row["guard_path"],candidate/guard_path)
    sources.append({"path":guard_path,"module":f"review.Row{packet}Contract",**binding(raw)})
    original_path="original/"+PurePosixPath(row["original_path"]).name
    raw=stage(bundle,row["original_path"],candidate/original_path)
    original_entry={"path":original_path,**binding(raw)}
    require(original_entry["git_blob"]==row["original_blob"], "Original input changed")
    text=raw.decode("utf-8")
    literals=re.findall(r"\b0x[0-9a-fA-F]+\b",text)
    require(len(literals)==2 and all(value==row["packed"] for value in literals),
            "Original packed literal differs")
    row_table="ordinaryRows" if row["mode"]=="ordinary" else "sixHoleRows"
    cell_table="ordinaryCells" if row["mode"]=="ordinary" else "sixHolesCells"
    require(f"{row_table}[{row['position']}]? = some {row['base']}" in text
            and f"{cell_table}[{row['position']}]?" in text
            and f"test .{row['mode']} {row['base']} {row['packed']} = true" in text
            and f"(searchMode {row['base']} 53 .{row['mode']}).unresolved = 0" in text,
            "Original literal signature differs")
    targets=CORE_TARGETS+[namespace+".initial",namespace+".cutoff_exact"]
    targets += [namespace+f".segment{i:02}" for i in range(segment_count)]
    targets += [namespace+"."+name for name in ["residual_closed","position","accepted","closed"]]
    targets += [namespace+"Review."+name for name in ["position_exact","accepted_exact","closed_exact"]]
    result={"schema_version":1,"session_id":SESSION,"claim_commit":CLAIM,
            "source_commit":None,"generation_input_commit":input_commit,
            "source_provenance":"Generated in this run; sources are not asserted present in the input commit.",
            "original_source_commit":ORIGINAL,
            "scope":f"Exact original H3 packet row {packet} only, {row['mode']} index {row['position']}, base {row['base']}, unchanged position/accepted/closed. No whole H3, root, stock or upstream verdict.",
            "contract_module":f"review.Row{packet}Contract",
            "sources":sources,"inputs":[original_entry],"axiom_targets":targets}
    path=candidate/"source-manifest.json"
    write_json(path,result)
    return path

def run_proof_gate(verifier,bundle,candidate,source_manifest,toolchain,runtime_path,runtime_hash,output):
    command=[sys.executable,"-I",str(safe_file(bundle,"harness/verify.py")),
             "--source-root",str(candidate),"--manifest",str(source_manifest),
             "--manifest-sha256",verifier.file_digest(source_manifest),
             "--toolchain",str(toolchain),"--runtime-manifest",str(runtime_path),
             "--runtime-manifest-sha256",runtime_hash,"--output",str(output/"verification"),
             "--memory-mib","3500","--compile-seconds","300","--kernel-seconds","300"]
    invocation={"argv":command,"started_utc":now()}
    started=time.monotonic()
    with (output/"verifier.stdout").open("w",encoding="utf-8") as out, \
         (output/"verifier.stderr").open("w",encoding="utf-8") as err:
        process=subprocess.Popen(command,stdout=subprocess.PIPE,stderr=err,
                                 stdin=subprocess.DEVNULL,text=True)
        for line in process.stdout:
            out.write(line)
            out.flush()
            print(line,end="",flush=True)
        code=process.wait()
    invocation.update({"exit_code":code,"finished_utc":now(),"elapsed_seconds":time.monotonic()-started})
    write_json(output/"verifier-command.json",invocation)
    result=json.loads((output/"verification/result.json").read_bytes())
    require(code==0 and result["status"]=="passed", "Strict proof closure failed")
    require(not (output/"verifier.stderr").read_bytes(), "Verifier process emitted stderr")
    return result

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bundle",required=True,type=Path)
    parser.add_argument("--manifest-sha256",required=True)
    parser.add_argument("--toolchain",required=True,type=Path)
    parser.add_argument("--output",required=True,type=Path)
    parser.add_argument("--row",required=True,type=int,choices=sorted(ROW_IDS))
    parser.add_argument("--input-commit",required=True)
    args=parser.parse_args()
    require(re.fullmatch("[0-9a-f]{40}",args.input_commit) is not None,"Invalid input Git commit")
    output=args.output.resolve()
    require(not output.exists(),"Refusing to overwrite previous evidence")
    output.mkdir(parents=True)
    summary={"schema_version":1,"session_id":SESSION,"packet":args.row,"status":"failed",
             "started_utc":now(),"stock_checker_verdict":None,"upstream_publication":None,
             "input_commit":args.input_commit}
    verifier=None
    try:
        bundle=args.bundle.resolve(strict=True)
        toolchain=args.toolchain.resolve(strict=True)
        manifest,manifest_raw=authenticate(bundle,args.manifest_sha256)
        (output/"bundle-manifest.json").write_bytes(manifest_raw)
        row=next(item for item in manifest["rows"] if item["packet"]==args.row)
        verifier=import_verifier(safe_file(bundle,"harness/verify.py"))
        runtime_path,runtime_hash=pin_runtime(toolchain,verifier)
        summary["runtime_manifest_sha256"]=runtime_hash
        generation=output/"generation"
        project=generation/"project"
        project.mkdir(parents=True)
        (generation/"tmp").mkdir()
        for dep in manifest["dependencies"]:
            stage(bundle,dep["bundle_path"],project/(dep["module"].replace(".","/")+".lean"))
        generator=project/f"GenerateRow{args.row}.lean"
        stage(bundle,row["generator_path"],generator)
        environment={"PATH":str(toolchain/"bin")+":/usr/bin:/bin","LEAN_PATH":str(project),
                     "LANG":"C.UTF-8","LC_ALL":"C.UTF-8","TMPDIR":str(generation/"tmp")}
        recorder=verifier.Recorder(generation,project,environment,3500)
        strict=[str(toolchain/"bin/lean"),"--trust=0","-j1","-DElab.async=false",
                "-DwarningAsError=true","-M3500"]
        for dep in manifest["dependencies"]:
            path=dep["module"].replace(".","/")
            command=recorder.run("untrusted-bootstrap-"+dep["module"],
                                 strict+["-o",path+".olean",path+".lean"],300)
            require(not recorder.text(command,"stdout") and not recorder.text(command,"stderr"),
                    "Bootstrap compilation produced diagnostics")
        command=recorder.run("untrusted-native-cursor-generator",strict+["--run",generator.name],300)
        require(not recorder.text(command,"stderr"),"Untrusted generator produced stderr")
        data=project/f"row{args.row}-cursors.json"
        require(data.is_file(),"Native generator did not write cursor data")
        candidate=output/"candidate"
        candidate.mkdir()
        (candidate/data.name).write_bytes(data.read_bytes())
        emitter=candidate/f"emit_row{args.row}.py"
        stage(bundle,row["emitter_path"],emitter)
        command=recorder.run("untrusted-python-literal-emitter",[sys.executable,"-I",str(emitter)],300)
        require(not recorder.text(command,"stderr"),"Literal emitter produced stderr")
        source_manifest=make_proof_manifest(bundle,manifest,row,candidate,args.input_commit)
        generated=json.loads((candidate/f"row{args.row}-generated-manifest.json").read_bytes())
        summary["encoded_actions"]=row["actions"]
        summary["actual_segments"]=generated["segments"]
        summary["segment_fuel"]=row["fuel"]
        summary["max_segments"]=row["max_segments"]
        summary["generated_source_manifest"]={"path":str(source_manifest.relative_to(output)),
                                              **binding(source_manifest.read_bytes())}
        result=run_proof_gate(verifier,bundle,candidate,source_manifest,toolchain,
                              runtime_path,runtime_hash,output)
        authenticate(bundle,args.manifest_sha256)
        summary.update({"status":"passed","exact_original_row_accepted":args.row,
                        "commands_passed":result["commands_passed"],
                        "commands_total":result["commands_total"],
                        "axiom_reports":result["axiom_reports"],
                        "kernel_replay_semantics":result["kernel_replay_semantics"]})
    except BaseException as exc:
        summary["failure"]={"type":type(exc).__name__,"message":str(exc)}
    finally:
        summary["finished_utc"]=now()
        write_json(output/"pipeline-result.json",summary)
        if verifier is not None:
            verifier.write_evidence_index(output)
        print(json.dumps({"packet":args.row,"status":summary["status"],
                          "failure":summary.get("failure")}),flush=True)
    return 0 if summary["status"]=="passed" else 1

if __name__=="__main__":
    sys.exit(main())
