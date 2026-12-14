#!/usr/bin/env python3
"""Authenticate the archived original 9a73 run; never execute Lean or a proof source."""
import base64, datetime, hashlib, importlib.util, json, pathlib, re, sys, zipfile

ROOT = pathlib.Path(__file__).resolve().parent
OUT = ROOT / "extracted"
ZIP = ROOT / "row726-run-49261198345.zip"
EXPECTED_ZIP = "b6e07f15d86f40d4ddccd709cfc13f3e4e5df56a33b9f685396051ef17a7fdbd"
HEAD = "4ccdf3aaccb4a6605ca77fc5b7453e5e15d2e9fe"
CHECKPOINT = "9ca23ca3d1727737c81a06f39f27e8fea1d185b9"
REPORT = ROOT / "authentication.json"
checks = []
def require(ok, name):
    if not ok:
        raise AssertionError(name)
    checks.append(name)
def info(raw):
    return {"bytes":len(raw), "sha256":hashlib.sha256(raw).hexdigest(),
            "git_blob":hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()}
def read(name):
    return (OUT / name).read_bytes()
def data(name):
    return json.loads(read(name))
def bound(raw, item):
    actual=info(raw)
    return all(actual[k] == item[k] for k in actual if k in item)

raw_zip = ZIP.read_bytes()
zip_binding = info(raw_zip)
require(len(raw_zip) == 3636611 and zip_binding["sha256"] == EXPECTED_ZIP, "actual_original_zip_digest_and_length")
with zipfile.ZipFile(ZIP) as z:
    names=z.namelist()
    require(len(names)==197 and len(set(names))==197, "exact_unique_zip_inventory")
    for name in names:
        require(z.read(name)==read(name), "zip_entry_exact:"+name)
inventory=data("evidence-index.json")
require(len(inventory)==195 and {x["path"] for x in inventory} == set(names)-{"evidence-index.json","critical-export-index.json"}, "complete_evidence_index")
for item in inventory:
    require(bound(read(item["path"]),item), "evidence_digest:"+item["path"])

bindings=json.loads((ROOT/"immutable-bindings.json").read_text())
require(bindings["original_control_commit"]==HEAD and bindings["source_checkpoint"]==CHECKPOINT, "immutable_pin_identity")
require(len(bindings["source_bindings"])==82 and all(x["match"] for x in bindings["source_bindings"]), "all_82_remote_source_bindings")
require(len(bindings["control_bindings"])==6 and all(x["match"] for x in bindings["control_bindings"]), "all_six_remote_control_bindings")
for entry in bindings["source_bindings"]:
    require(bound(read("inputs/"+entry["path"]),entry), "actual_remote_bound_input:"+entry["commit"]+":"+entry["path"])
for entry in bindings["control_bindings"]:
    require(bound(read("harness/"+entry["path"].split("/")[-1]),entry), "actual_remote_bound_control:"+entry["path"])
header=bindings["original_source"]
require(header["commit"]=="61fa3e91347285df3e135ed9ecc204f34b9a0f56" and header["sha256"]=="39caeea7050c2fb055eb770e6212bd61e5efa285929410ddf04915c4085c1056", "original_61fa_header")

manifest=data("harness/manifest.json")
receipt=data("receipt.json")
commands=data("commands.json")
launch=data("harness/launch.json")
require(info(read("harness/verify.py"))["sha256"]=="cd8ee94888da2026935df7a5b1e8fcf736083dfdbcd761ac6afda977e0964ead", "frozen_original_driver")
# Loading only definitions is safe after reading and hashing the entire frozen driver.
# Calling main, subprocesses, or Lean is forbidden in this reviewer.
def deny_process(event, args):
    if event in ("subprocess.Popen","os.system","os.posix_spawn","os.fork"):
        raise RuntimeError("reviewer must not launch a child process")
sys.addaudithook(deny_process)
spec=importlib.util.spec_from_file_location("frozen_9a73_source_validator", OUT/"harness/verify.py")
validator=importlib.util.module_from_spec(spec)
spec.loader.exec_module(validator)
sources_by_path={str(p.relative_to(OUT/"inputs")):p.read_bytes() for p in (OUT/"inputs").rglob("*") if p.is_file()}
stage,sources,facts,_=validator.validate_source_bytes(manifest,sources_by_path)
require(len(sources)==12 and stage["selected_source_bytes"]==404535, "static_closed_source_contracts")
require(receipt["verified_source_bindings"]==sources, "recorded_source_inventory")
source_manifest=data("source-manifest.json")
require(source_manifest=={"mode":"full","selected_source_bytes":404535,"sources":facts}, "full_source_manifest")
require(receipt["status"]=="ROW726_ACCEPTED" and receipt["success"] is True and receipt["original_row_726_proved"] is True and receipt["whole_H3_proved"] is False and receipt["stock_verdict"] is None, "exact_original_scoped_status")
require(receipt["session_id"]=="sess-20261214-0603-a4gm" and receipt["control_head"]==HEAD and receipt["mode"]=="full", "original_session_and_control")
require(receipt["workflow"]["GITHUB_RUN_ID"]=="49261198345" and receipt["workflow"]["GITHUB_RUN_ATTEMPT"]=="1" and receipt["workflow"]["GITHUB_SHA"]==HEAD, "original_run_identity")
require(launch["enabled"] is True and launch["mode"]=="full", "original_launch")
for filename,digest in launch["pins"].items():
    require(info(read("harness/"+filename))["sha256"]==digest, "launch_pin:"+filename)
for key,filename in [("runner_sha256","verify.py"),("manifest_sha256","manifest.json"),("launch_sha256","launch.json")]:
    require(receipt[key]==info(read("harness/"+filename))["sha256"], "receipt_control_pin:"+key)

ordered=[x["module"] for x in sources]
expected_labels=["install-lean","lean-version"]+[x+s for x in ordered for s in [".source",".native"]]
require(len(commands)==receipt["command_count"]==26 and [x["label"] for x in commands]==expected_labels and [x["index"] for x in commands]==list(range(26)), "26_complete_ordered_commands")
require(set(receipt["modules"])==set(ordered), "12_exact_module_records")
policy=validator.POLICY
require(receipt["resource_policy"]==manifest["resource_policy"]==policy, "original_3500_resource_policy")
bindir="/home/runner/work/_temp/ced9-lean/lean-4.33.1-linux/bin"
native="/home/runner/work/math-work/math-work/result/native"
flags=["--trust=0","-j1","-M3500","-DElab.async=false","-DwarningAsError=true","-DautoImplicit=false","-DrelaxedAutoImplicit=false","--json"]
previous_finish=None
max_rss=0
for command in commands:
    require(command["status"]=="passed" and command["exit_code"]==0 and not any(command[k] for k in ["timed_out","memory_limit_hit","output_limit_hit"]) and not command.get("failure_reason"), "command_success:"+command["label"])
    require(command["resource_policy"]==policy and 0<command["timeout_seconds"]<=300 and command["elapsed_seconds"]<=command["timeout_seconds"], "command_bounds:"+command["label"])
    start=datetime.datetime.fromisoformat(command["started_utc"]); finish=datetime.datetime.fromisoformat(command["finished_utc"])
    require(finish>=start and (previous_finish is None or start>=previous_finish), "sequential_original_commands:"+command["label"])
    previous_finish=finish
    for field in ["stdout","stderr","resources"]:
        require(bound(read(command[field]["path"]),command[field]), "command_raw_digest:"+command["label"]+":"+field)
    prefix="logs/"+str(command["index"]).zfill(3)+"-"+command["label"]
    require(data(prefix+".json")==command, "individual_command_record:"+command["label"])
    samples=[json.loads(line) for line in read(command["resources"]["path"]).splitlines()]
    require(samples and max(x["rss_bytes"] for x in samples)==command["sampled_group_peak_rss_bytes"], "raw_rss_peak:"+command["label"])
    require(all(x["seconds"]>=0 and x["rss_bytes"]>=0 for x in samples) and [x["seconds"] for x in samples]==sorted(x["seconds"] for x in samples), "raw_rss_order:"+command["label"])
    require(command["sampled_group_peak_rss_bytes"]<=3500*1024*1024 and command["wait4_peak_rss_bytes"]<=3500*1024*1024, "rss_budget:"+command["label"])
    max_rss=max(max_rss,command["sampled_group_peak_rss_bytes"])
    require(command["stdout"]["bytes"]+command["stderr"]["bytes"]<=32*1024*1024, "output_budget:"+command["label"])
    if command["index"]:
        require(read(command["stderr"]["path"])==b"", "proof_tool_stderr_empty:"+command["label"])
        require(command["cwd"]==native and command["environment"]=={"LANG":"C.UTF-8","LC_ALL":"C.UTF-8","LEAN_IMPORT_WORKERS":"1","LEAN_NUM_THREADS":"1","LEAN_PATH":native,"PATH":bindir+":/usr/bin:/bin"}, "isolated_exact_environment:"+command["label"])
require(commands[0]["argv"]==["bash","/home/runner/work/math-work/math-work/control/verification/erdos1052/session-a4gm/row726/compact-gate/install-lean.sh"], "installer_argv")
require(commands[1]["argv"]==[bindir+"/lean","--version"], "version_argv")
version="Lean (version 4.33.1, x86_64-unknown-linux-gnu, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6, Release)"
require(read(commands[1]["stdout"]["path"])==(version+"\n").encode() and read("lean-version.txt")==(version+"\n").encode(), "exact_version_streams")
toolchain=data("toolchain.json")
require(toolchain["verified_archive_sha256"]==validator.ARCHIVE_SHA and toolchain["binary_sha256"]==validator.BINARIES and toolchain["lean_version"]==version, "authenticated_original_toolchain")
all_reports=[]
for j,item in enumerate(sources):
    name=item["module"]; rel=item["stage_path"]; obj=str(pathlib.PurePosixPath(rel).with_suffix(".olean"))
    compile_command,replay=commands[2+2*j:4+2*j]
    require(compile_command["argv"]==[bindir+"/lean",*flags,"-o",obj,rel], "strict_compile_argv:"+name)
    require(replay["argv"]==[bindir+"/leanchecker","-v",name] and read(replay["stdout"]["path"])==("replaying "+name+"\n").encode(), "exact_target_native_replay:"+name)
    reports=validator.axiom_reports(read(compile_command["stdout"]["path"]),item.get("axiom_targets",[]))
    parsed=[json.loads(line) for line in read(compile_command["stdout"]["path"]).splitlines() if line.strip()]
    ordered_names=[re.match(r"'([^']+)'", " ".join(x["data"].split()))[1] for x in parsed]
    require(ordered_names==item.get("axiom_targets",[]), "exact_ordered_axiom_reports:"+name)
    if reports:
        require(receipt["axiom_reports"][name]==reports, "recorded_axioms:"+name)
        all_reports+=list(reports)
    record=receipt["modules"][name]
    require(record["source"]==item and record["compile_passed"] is True and record["native_replay_passed"] is True and record["verified"] is True, "complete_module_status:"+name)
    require(data("modules/"+name+".json")==record, "individual_module_record:"+name)
    require(bound(read("native/"+rel),item) and read("native/"+rel)==read("inputs/"+item["repo_path"]), "native_source_bytes:"+name)
    require(set(record["native_files"])=={rel,obj}, "exact_native_pair:"+name)
    for path,binding in record["native_files"].items():
        require(bound(read("native/"+path),binding), "actual_native_bytes:"+path)
require(len(all_reports)==82 and len(set(all_reports))==68, "82_reports_68_unique_14_repeats")
native_manifest=data("native-manifest.json")
require(len(native_manifest)==24 and {x["path"] for x in native_manifest}=={str(p.relative_to(OUT/"native")) for p in (OUT/"native").rglob("*") if p.is_file()}, "complete_native_inventory")
for entry in native_manifest:
    require(bound(read("native/"+entry["path"]),entry), "native_manifest_bytes:"+entry["path"])

log=(ROOT/"job.log").read_text()
logged_commands=[]
chunks={}
for line in log.splitlines():
    for marker in ["ROW726A4GM_COMMAND ","ROW726A4GM_EXPORT "]:
        if marker in line:
            raw_marker=line.split(marker,1)[1]
            if not raw_marker.startswith("{"):
                continue  # Runner echoes the Python print source; only emitted JSON is data.
            value=json.loads(raw_marker)
            if marker.startswith("ROW726A4GM_COMMAND"):
                logged_commands.append(value)
            else:
                chunks.setdefault(value["path"],[]).append(value)
require(logged_commands==commands, "all_command_records_match_original_job_log")
critical=data("critical-export-index.json")
require(critical["format"]=="raw-base64-utf8-v1" and critical["compression"] is None and critical["chunk_bytes"]==12000, "original_export_format")
require(set(chunks)=={x["path"] for x in critical["files"]}|{"critical-export-index.json"}, "complete_raw_log_export_inventory")
for path,parts in chunks.items():
    parts.sort(key=lambda p:p["part"])
    require([p["part"] for p in parts]==list(range(1,parts[0]["parts"]+1)), "raw_export_chunk_order:"+path)
    require(all(p["encoding"]=="base64" and p["compression"] is None and p["parts"]==len(parts) and p["bytes"]==parts[0]["bytes"] and p["sha256"]==parts[0]["sha256"] for p in parts), "raw_export_chunk_contract:"+path)
    raw=b"".join(base64.b64decode(p["base64"],validate=True) for p in parts)
    require(raw==read(path) and bound(raw,parts[0]), "raw_export_equals_actual_zip:"+path)
for entry in critical["files"]:
    require(bound(read(entry["path"]),entry), "critical_index_bytes:"+entry["path"])
require(bindings["job_api"]["jobs"][0]["id"]==151555328281 and bindings["job_api"]["jobs"][0]["conclusion"]=="success", "original_job_api")
artifact=bindings["artifact_api"]["artifacts"][0]
require(artifact["id"]==16739280380 and artifact["digest"]=="sha256:"+EXPECTED_ZIP and artifact["size_in_bytes"]==len(raw_zip) and artifact["workflow_run"]["head_sha"]==HEAD, "original_artifact_api")
wall=(datetime.datetime.fromisoformat(receipt["finished_utc"])-datetime.datetime.fromisoformat(receipt["started_utc"])).total_seconds()
require(wall<2700, "original_job_budget")
result={"schema_version":1,"review_session":"sess-20261214-0603-a4gm","original_author_session":"sess-20261214-0600-9a73",
"status":"AUTHENTICATED_ORIGINAL_ROW726_ACCEPTANCE","run_id":49261198345,"job_id":151555328281,"control_commit":HEAD,
"source_checkpoint":CHECKPOINT,"artifact_id":16739280380,"actual_zip_binding":zip_binding,
"receipt_binding":info(read("receipt.json")),"job_log_binding":info((ROOT/"job.log").read_bytes()),
"zip_entries":197,"evidence_entries":195,"strict_compiles":12,"target_native_replays":12,"actual_commands":26,
"unique_named_axiom_reports":68,"total_named_reports":82,"repeated_final_reports":14,
"original_segments":27,"original_actions":861,"encoded_actions":858,"zero_word_tail_actions":3,
"actual_native_objects_hashed":12,"source_git_binding_checks":82,"control_git_binding_checks":6,
"raw_export_files":len(chunks),"raw_export_chunks":sum(len(x) for x in chunks.values()),
"driver_wall_seconds":wall,"max_sampled_rss_bytes":max_rss,"checks_passed":len(checks),"checks":checks,
"reviewer_executed_lean":False,"reviewer_generated_witness":False,"source_modified":False,
"official_stock_checked":False,"whole_H3_proved":False,
"scope":"Original unchanged row726 acceptance, authenticated from the original hosted execution and complete artifact bytes; no new Lean run."}
REPORT.write_text(json.dumps(result,indent=2,sort_keys=True)+"\n")
print(json.dumps({k:v for k,v in result.items() if k!="checks"},sort_keys=True))
