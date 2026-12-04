#!/usr/bin/env python3
"""Bounded complete individual-step catalog refutation with sharded audits using exactly verified inherited objects."""
from __future__ import annotations
import argparse, contextlib, hashlib, importlib.util, io, json, math, os, re, shutil
import signal, subprocess, time
from concurrent.futures import ThreadPoolExecutor, as_completed
from datetime import datetime, timezone, timedelta
from pathlib import Path

HERE = Path(__file__).resolve().parent
BASE_SHA = "daa9b5b06d4d2c15a3ca5ebcd49f7830bce86c141c355a10fbbe700ab97119f6"
REQUEST_SHA = "ff6115b73aecc11ddd6252a13bbcc3db92a7c4c0572f5225687a04e38acd036e"
def need(ok, message):
    if not ok: raise ValueError(message)
def sha(path): return hashlib.sha256(Path(path).read_bytes()).hexdigest()
need(sha(HERE / "run_hosted.py") == BASE_SHA, "Pinned base runner changed")
need(sha(HERE / "helper-request.json") == REQUEST_SHA, "Pinned full request changed")
spec = importlib.util.spec_from_file_location("pinned_probe_runner", HERE / "run_hosted.py")
B = importlib.util.module_from_spec(spec)
spec.loader.exec_module(B)
C = json.loads((HERE / "helper-request.json").read_text())
need(C["pins"] == B.PINS and C["total_theorem_count"] == 19927, "Runtime or theorem scope changed")
MODULES = C["modules"]
NAMES = [m["name"] for m in MODULES]
BY_NAME = {m["name"]:m for m in MODULES}
R = C["resource_policy"]
U = C["reuse"]
INHERITED = U["module_names"]
GROUPS = [g["module"] for g in C["proof_groups"]]
GROUP_BY_NAME = {g["module"]:g for g in C["proof_groups"]}
PILOT = C["pilot_group"]
ROOT = C["root_module"]
B.MODULES = NAMES
B.MODULE_HASHES = {m["name"]:m["sha256"] for m in MODULES}
B.MODULE_IMPORTS = {m["name"]:m["imports"] for m in MODULES}
B.PACKET_KIND = C["packet_kind"]
B.PACKET_REVISION = C["packet_revision"]
B.THEOREM_COUNT = 19927
B.NEW_THEOREM_COUNT = 19915
B.DEPENDENCY_THEOREM_COUNT = 12
B.ORIGINAL_MODULES = []
B.MODULE_SECONDS = R["module_seconds"]
B.AUDIT_SECONDS = R["audit_reserve_seconds"]
B.COMPILE_SECONDS = R["global_seconds"]

def sha_bytes(raw): return hashlib.sha256(raw).hexdigest()
def names_of(modules): return [d for m in modules for d in m["declarations"]]
def final_scope(success=None):
    selected=set(NAMES if success is None else success)
    scope=[]
    for m in MODULES:
        if m["name"] not in selected: continue
        value=dict(m)
        if m["name"] in GROUPS: value["declarations"]=[m["declarations"][-1]]
        scope.append(value)
    return scope

def request(packet):
    need(sha(packet/"helper-request.json")==REQUEST_SHA,"Request changed")
    need(sha(packet/"run_hosted.py")==BASE_SHA,"Base runner changed")
    need(C["research_helpers_only"] is True and all(C[k] is False for k in
        ("official_checked","full_root_accepted","publication_ready","full_catalog_refutation_kernel_checked")),
        "Official or pre-execution acceptance scope changed")
    generation=C["generation"]
    need(sha(packet/"build_certificate.py")==generation["base_generator_sha256"],"Base generator changed")
    need(sha(packet/"build_atomic_certificate.py")==generation["atomic_generator_sha256"],"Atomic generator changed")
    path=packet/"reference/generated-manifest.json"
    need(path.stat().st_size==generation["manifest_bytes"] and sha(path)==generation["manifest_sha256"],
         "Generated source manifest changed")
    actual=json.loads(path.read_text())
    need(actual["mode"]=="all_individual_steps" and actual["kernel_checked"] is False
        and actual["official_checked"] is False and actual["full_root_accepted"] is False,
        "Generated proof scope changed")
    need(actual["ordered_modules"]==NAMES and len(NAMES)==87,"Module inventory changed")
    need(actual["groups"]==C["proof_groups"] and actual["pilot"]["module"]==PILOT,"Group partition changed")
    position=0
    for group in C["proof_groups"]:
        need(group["start"]==position and group["dense_start"]==56519+position
             and 1<=group["count"]<=256,"Noncontiguous positive trace partition")
        position+=group["count"]
    need(position==19836 and sum(g["hints"] for g in C["proof_groups"])==1183030 and len(GROUPS)==78,
         "Incomplete positive trace coverage")
    loaded={"Std.Sat.CNF","Mathlib.Data.Nat.Bitwise"}
    declarations=[]
    for m in MODULES:
        name=m["name"];path=packet/m["source"]
        need(m["source"]=="derived/"+name+".lean" and path.stat().st_size==m["bytes"] and sha(path)==m["sha256"],
             "Source bytes changed: "+name)
        policy=B.source_policy(path)
        imports=re.findall(r"^import\s+(\S+)\s*$",B.lean_code(path.read_text()),re.M)
        need(imports==m["imports"] and set(imports)<=loaded,"Import inventory changed: "+name)
        need(m["local_imports"]==[x for x in imports if x in NAMES],"Local imports changed")
        need(policy["declared_theorems"]==m["declarations"],"Theorem inventory changed: "+name)
        need(m["execution_kind"]==("reused_verified" if name in INHERITED else "fresh_compile"),
             "Compilation origin changed")
        declarations+=m["declarations"];loaded.add(name)
    need(len(declarations)==len(set(declarations))==19927,"Expected every declared theorem")
    need(actual["required_reports"]==declarations[8:] and len(actual["required_reports"])==19919,
         "Generated theorem inventory differs")
    need(sha_bytes(("\n".join(actual["required_reports"])+"\n").encode())==
         generation["generated_report_inventory_sha256"],"Generated report inventory changed")
    audit=C["audit_policy"]
    need(sha_bytes(("\n".join(declarations)+"\n").encode())==audit["required_declaration_inventory_sha256"]
        and names_of(final_scope())==audit["final_declarations"] and len(audit["final_declarations"])==91,
        "Complete or final audit inventory changed")
    need(sum(len(BY_NAME[n]["declarations"]) for n in GROUPS)==19914,"Group report count changed")
    for name,key in (("pinned-statement.lean","statement_sha256"),("lake-manifest.json","manifest_sha256")):
        need(sha(packet/"reference"/name)==B.PINS[key],"Reference input changed")
    need(sha(packet/"reference/passed-probe-artifact-integrity.json")==U["reference_integrity_sha256"],
         "Prior integrity reference changed")
    need(sha(packet/"reference/passed-probe-receipt.json")==U["receipt_sha256"],"Prior receipt changed")
    calibration=packet/"reference/passed-atomic-pilot-receipt.json"
    need(calibration.stat().st_size==C["calibration_evidence"]["receipt_bytes"] and
        sha(calibration)==C["calibration_evidence"]["receipt_sha256"],"Measured pilot receipt changed")
    return C
B.request=request

def verify_inherited(packet, prior):
    ref = json.loads((packet / "reference/passed-probe-artifact-integrity.json").read_text())
    need(sha(packet / "reference/passed-probe-artifact-integrity.json") ==
         U["reference_integrity_sha256"], "Inherited integrity reference changed")
    expected = {f["path"]:f for f in ref["files"]}
    actual = {str(p.relative_to(prior)) for p in prior.rglob("*") if p.is_file()}
    need(actual == set(expected), "Inherited artifact inventory changed")
    for name, identity in expected.items():
        path = prior / name
        need(not path.is_symlink() and path.stat().st_size == identity["bytes"] and
             sha(path) == identity["sha256"], "Inherited artifact member changed: " + name)
    path = prior / "research-helper-receipt.json"
    need(path.stat().st_size == U["receipt_bytes"] and sha(path) == U["receipt_sha256"],
         "Inherited receipt changed")
    receipt = json.loads(path.read_text())
    need(all(receipt.get(k) is True for k in
             ("helper_check_passed","kernel_compile_success","axioms_allowed","pinned_inputs_verified")),
         "Inherited receipt did not pass")
    need(receipt["pins"] == B.PINS and receipt["evidence_commit"] == U["evidence_commit"] and
         receipt["official_checked"] is False, "Inherited runtime or evidence identity changed")
    for name,key in (("helper-request.json","request_sha256"),
                     ("run_hosted.py","driver_sha256"),("run_hosted.sh","shell_sha256")):
        need(sha(prior / name) == U[key], "Inherited checker source changed")
    ledger = json.loads((prior / "compile-ledger.json").read_text())
    need(ledger == receipt["compile_ledger"] and ledger["all_modules_compiled"] is True,
         "Inherited compile ledger changed")
    rows = {row["module"]:row for row in ledger["modules"]}
    need(list(rows) == INHERITED, "Inherited module list changed")
    names = [d for m in MODULES if m["name"] in INHERITED for d in m["declarations"]]
    need(len(names) == 12 and set(receipt["axioms"]) == set(names) and
         not receipt["missing_axiom_reports"] and not receipt["duplicate_axiom_reports"] and
         all(set(a) <= B.ALLOWED_AXIOMS for a in receipt["axioms"].values()),
         "Inherited axiom reports incomplete or disallowed")
    for name in INHERITED:
        row = rows[name]
        need(row["kernel_compile_success"] is True and row["exit_code"] == 0 and
             row["source_sha256"] == BY_NAME[name]["sha256"] ==
             sha(prior / "source" / (name + ".lean")) and
             row["olean_sha256"] == U["olean_sha256"][name] ==
             sha(prior / "build" / (name + ".olean")),
             "Inherited source/object identity changed: " + name)
    validation = {"status":"reused_verified","run_id":U["run_id"],"job_id":U["job_id"],
        "artifact_id":U["artifact_id"],"evidence_commit":U["evidence_commit"],
        "receipt_sha256":U["receipt_sha256"],"zip_sha256":U["zip_sha256"],
        "verified_file_count":len(expected),"module_names":INHERITED,
        "fresh_kernel_compilation_performed":False,"official_checked":False}
    return validation, rows

def prepare(args):
    B.prepare(args)
    packet, prior, out = map(lambda p:Path(p).resolve(), (args.packet,args.reuse,args.results))
    inherited, _ = verify_inherited(packet, prior)
    B.save(out / "reuse-validation.json", inherited)
    evidence = out / "inherited-evidence"
    evidence.mkdir(exist_ok=True)
    for name in ("research-helper-receipt.json","compile-ledger.json","source-validation.json",
                 "post-validation.json","helper-request.json","run_hosted.py","run_hosted.sh",
                 "dependency-heads.tsv","lean-version.txt","A214294IndependentHelperAudit.lean",
                 "A214294IndependentHelperAudit.jsonl","A214294IndependentHelperAudit.stderr.log"):
        shutil.copyfile(prior / name, evidence / name)
    shutil.copyfile(packet / "reference/passed-probe-artifact-integrity.json",
                    evidence / "artifact-integrity.json")
    for name in ("run_full_atomic.py","build_atomic_certificate.py","fetch_previous.py"):
        shutil.copyfile(packet / name, out / name)
    validation = json.loads((out / "source-validation.json").read_text())
    validation.update(atomic_driver_sha256=sha(packet / "run_full_atomic.py"),
        atomic_generator_sha256=sha(packet / "build_atomic_certificate.py"),
        fetcher_sha256=sha(packet / "fetch_previous.py"),inherited_modules_reused_verified=True,
        scope="Concrete catalog refutation with complete sharded audits; inherited objects are not freshly compiled.")
    shutil.copyfile(packet/"reference/passed-atomic-pilot-receipt.json",out/"calibration-receipt.json")
    (out/"required-declarations.txt").write_text("\n".join(names_of(MODULES))+"\n")
    B.save(out / "source-validation.json", validation)

def peak_rss(pid):
    try:
        value = Path("/proc/" + str(pid) + "/status").read_text()
        match = re.search(r"^VmHWM:\s+(\d+)\s+kB$", value, re.M)
        return int(match.group(1)) if match else None
    except OSError: return None

def compile_one(lean, name, source, out, env, cap, deadline):
    log, err = out / (name + ".jsonl"), out / (name + ".stderr.log")
    obj = out / "build" / (name + ".olean")
    need(not obj.exists(), "Fresh module object already exists")
    cmd = [lean,"-j1","--json","-DautoImplicit=false","-DmaxHeartbeats=1000000",
           "-DmaxRecDepth=4096","-o",str(obj),str(source)]
    started = time.monotonic()
    remaining = max(0.0, min(cap,deadline-started))
    started_utc = B.stamp()
    end_utc = (datetime.now(timezone.utc)+timedelta(seconds=remaining)).isoformat()
    stopped, code, pid, rss = None, 125, None, None
    before, after = None, None
    with log.open("w") as stdout, err.open("w") as stderr:
        if remaining <= 0: stopped = "compile_deadline"
        else:
            before = B.read_cgroup_memory_events()
            p = subprocess.Popen(cmd,cwd=source.parent,env=env,stdout=stdout,stderr=stderr,
                                 start_new_session=True)
            pid = p.pid
            while p.poll() is None:
                measured = peak_rss(pid)
                if measured is not None: rss = max(rss or 0,measured)
                if time.monotonic()-started >= remaining:
                    stopped = "module_timeout" if remaining == cap else "compile_deadline"
                elif rss is not None and rss > R["process_rss_abort_kib"]: stopped = "process_rss_limit"
                elif shutil.disk_usage(out).free < B.RESERVE_BYTES: stopped = "disk_reserve"
                if stopped:
                    try: os.killpg(pid,signal.SIGTERM)
                    except ProcessLookupError: pass
                    try: p.wait(timeout=2)
                    except subprocess.TimeoutExpired:
                        try: os.killpg(pid,signal.SIGKILL)
                        except ProcessLookupError: pass
                        p.wait()
                    break
                time.sleep(0.2)
            code = p.wait()
            after = B.read_cgroup_memory_events()
    messages,bad = B.parse_messages(log)
    errors = [m for m in messages if m.get("severity") == "error"]
    ok = code == 0 and stopped is None and not errors and not bad and obj.is_file() and obj.stat().st_size > 0
    row = {"module":name,"command":cmd,"timeout_seconds":remaining,"configured_cap_seconds":cap,
        "started_utc":started_utc,"deadline_utc":end_utc,"elapsed_seconds":time.monotonic()-started,
        "exit_code":code,"stopped_for":stopped,"kernel_compile_success":bool(ok),
        "fresh_kernel_compilation_performed":True,"scheduler_action":"compile",
        "source_sha256":sha(source),"stdout_sha256":sha(log),"stderr_sha256":sha(err),
        "compiler_errors":errors,"json_parse_error_lines":bad,"process_id":pid,"peak_rss_kib":rss,"process_rss_abort_kib":R["process_rss_abort_kib"],
        "cgroup_memory_events_before":before,"cgroup_memory_events_after":after}
    if ok: row["olean_sha256"] = sha(obj)
    elif obj.exists():
        row["unaccepted_object_sha256"] = sha(obj)
        obj.rename(out / (name + ".unaccepted.olean"))
    return row

def inherited_row(name, old, prior, out):
    for suffix in (".jsonl",".stderr.log"):
        shutil.copyfile(prior / (name+suffix),out / (name+suffix))
    obj = out / "build" / (name+".olean")
    need(not obj.exists(),"Inherited object copy already exists")
    shutil.copyfile(prior / "build" / (name+".olean"),obj)
    need(sha(obj) == U["olean_sha256"][name],"Inherited object copy changed")
    return {"module":name,"command":[],"timeout_seconds":0,"elapsed_seconds":0,
        "exit_code":None,"stopped_for":None,"kernel_compile_success":True,
        "fresh_kernel_compilation_performed":False,"scheduler_action":"reused_verified",
        "source_sha256":BY_NAME[name]["sha256"],"olean_sha256":sha(obj),
        "stdout_sha256":sha(out/(name+".jsonl")),"stderr_sha256":sha(out/(name+".stderr.log")),
        "compiler_errors":[],"json_parse_error_lines":[],"prior_run_id":U["run_id"],
        "prior_job_id":U["job_id"],"prior_artifact_id":U["artifact_id"],
        "prior_receipt_sha256":U["receipt_sha256"],"prior_elapsed_seconds":old["elapsed_seconds"],
        "prior_exit_code":old["exit_code"],"local_imports":BY_NAME[name]["local_imports"]}

def audit_name(name):
    return "CatalogAtomicAudit%03d"%GROUP_BY_NAME[name]["number"]

def read_reports(path):
    messages,bad=B.parse_messages(path)
    reports={};duplicates=[]
    pattern=re.compile(r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$")
    for m in messages:
        match=pattern.fullmatch(str(m.get("data","")).strip())
        if match:
            name=match.group(1)
            if name in reports:duplicates.append(name)
            reports[name]=[] if match.group(2) is None else [
                x.strip() for x in match.group(2).split(",") if x.strip()]
    errors=[m for m in messages if m.get("severity")=="error"]
    return reports,duplicates,bad,errors

def record_file(out,row):
    path=out/"records"/(row["module"]+".json")
    B.save(path,row)
    return {"path":str(path.relative_to(out)),"bytes":path.stat().st_size,"sha256":sha(path)}

def make_group_receipt(out,name,row,audit):
    required=BY_NAME[name]["declarations"]
    reports,duplicates,bad,errors=read_reports(out/(audit_name(name)+".jsonl"))
    allowed=set(reports)==set(required) and not duplicates and not bad and not errors and all(
        set(a)<=B.ALLOWED_AXIOMS for a in reports.values())
    passed=bool(row.get("kernel_compile_success") is True and audit.get("kernel_compile_success") is True
        and row.get("fresh_kernel_compilation_performed") is True and audit.get("fresh_kernel_compilation_performed") is True
        and row.get("source_sha256")==BY_NAME[name]["sha256"] and allowed)
    value={"kind":"independent_complete_catalog_group_audit","created_utc":B.stamp(),
        "module":name,"group":GROUP_BY_NAME[name],"required_declarations":required,
        "required_report_count":len(required),"required_name_inventory_sha256":sha_bytes(("\n".join(required)+"\n").encode()),
        "module_source_sha256":BY_NAME[name]["sha256"],"module_olean_sha256":row.get("olean_sha256"),
        "compiler_record":record_file(out,row),"audit_record":record_file(out,audit),
        "axioms":reports,"missing_axiom_reports":sorted(set(required)-set(reports)),
        "unexpected_axiom_reports":sorted(set(reports)-set(required)),"duplicate_axiom_reports":duplicates,
        "audit_json_parse_error_lines":bad,"audit_has_compiler_errors":bool(errors),
        "observed_axiom_report_count":len(reports),"kernel_compile_success":row.get("kernel_compile_success") is True,
        "fresh_audit_compile_success":audit.get("kernel_compile_success") is True,
        "axioms_allowed":bool(allowed),"group_check_passed":passed,
        "official_checked":False,"full_root_accepted":False,"publication_ready":False}
    path=out/"shard-receipts"/(name+".json")
    B.save(path,value)
    need(path.stat().st_size<=R["maximum_group_receipt_bytes"],"Group receipt exceeds fixed bound")
    return {"module":name,"path":str(path.relative_to(out)),"bytes":path.stat().st_size,"sha256":sha(path),
        "required_report_count":len(required),"observed_report_count":len(reports),"group_check_passed":passed}

def group_job(lean,packet,out,env,name,cap,deadline,skip_reason=None):
    source=packet/BY_NAME[name]["source"]
    audit_module=audit_name(name);audit_source=out/(audit_module+".lean")
    audit_source.write_text(B.audit_source({"modules":[BY_NAME[name]]}))
    if skip_reason:
        row=B.skipped_module(name,source,out,skip_reason,[PILOT] if name!=PILOT else [])
    elif time.monotonic()>=deadline:
        row=B.skipped_module(name,source,out,"group_deadline_exhausted")
    else:
        row=compile_one(lean,name,source,out,env,cap,deadline)
    row["local_imports"]=BY_NAME[name]["local_imports"]
    if row.get("kernel_compile_success") is not True:
        audit=B.skipped_module(audit_module,audit_source,out,"group_compile_failed",[name])
    elif time.monotonic()>=deadline:
        audit=B.skipped_module(audit_module,audit_source,out,"group_audit_deadline_exhausted",[name])
    else:
        audit=compile_one(lean,audit_module,audit_source,out,env,R["group_audit_seconds"],deadline)
    shard=make_group_receipt(out,name,row,audit)
    return {"module":row,"audit":audit,"shard":shard}

def runner_error_row(name,source,out,error):
    log=out/(name+".jsonl");stderr=out/(name+".stderr.log")
    if not log.exists():log.write_text("")
    if not stderr.exists():stderr.write_text("")
    detail=out/(name+".runner-error.txt");detail.write_text(repr(error)+"\n")
    row={"module":name,"command":[],"timeout_seconds":0,"elapsed_seconds":None,
        "exit_code":None,"stopped_for":"runner_exception","scheduler_action":"runner_error",
        "fresh_kernel_compilation_performed":None,"kernel_compile_success":False,
        "source_sha256":sha(source),"stdout_sha256":sha(log),"stderr_sha256":sha(stderr),
        "compiler_errors":[],"json_parse_error_lines":[],"runner_exception":repr(error),
        "runner_error_file":{"path":detail.name,"bytes":detail.stat().st_size,"sha256":sha(detail)}}
    previous=out/"records"/(name+".json")
    if previous.exists():
        preserved=out/(name+".before-runner-error.json")
        shutil.copyfile(previous,preserved)
        row["preserved_previous_record"]={"path":preserved.name,"bytes":preserved.stat().st_size,"sha256":sha(preserved)}
    obj=out/"build"/(name+".olean")
    if obj.exists():
        row["unaccepted_object_sha256"]=sha(obj)
        obj.rename(out/(name+".unaccepted.olean"))
    return row

def safe_group_job(lean,packet,out,env,name,cap,deadline,skip_reason=None):
    try:return group_job(lean,packet,out,env,name,cap,deadline,skip_reason)
    except Exception as error:
        source=packet/BY_NAME[name]["source"];auditor=audit_name(name);audit_source=out/(auditor+".lean")
        if not audit_source.is_file():audit_source.write_text(B.audit_source({"modules":[BY_NAME[name]]}))
        row=runner_error_row(name,source,out,error)
        audit=runner_error_row(auditor,audit_source,out,error)
        shard=make_group_receipt(out,name,row,audit)
        return {"module":row,"audit":audit,"shard":shard}

def plan_groups(pilot,available):
    row,audit=pilot["module"],pilot["audit"]
    reasons=[]
    if pilot["shard"]["group_check_passed"] is not True:reasons.append("pilot_group_or_complete_audit_failed")
    for r in (row,audit):
        if not isinstance(r.get("peak_rss_kib"),int) or r["peak_rss_kib"]>R["pilot_peak_rss_limit_kib"]:
            reasons.append("pilot_memory_measurement_missing_or_too_large:"+r["module"])
    caps={}
    elapsed=row.get("elapsed_seconds")
    if not isinstance(elapsed,(int,float)) or elapsed<=0:
        reasons.append("pilot_timing_unavailable");elapsed=R["pilot_seconds"]
    for name in GROUPS:
        if name==PILOT:continue
        estimate=math.ceil(R["group_startup_margin_seconds"]+R["calibration_factor"]*elapsed*
            GROUP_BY_NAME[name]["hints"]/GROUP_BY_NAME[PILOT]["hints"])
        cap=max(R["minimum_group_seconds"],estimate)
        if cap>R["maximum_group_seconds"]:reasons.append("group_hard_cap:"+name)
        caps[name]=min(cap,R["maximum_group_seconds"])
    workloads=[cap+R["group_audit_seconds"] for cap in caps.values()]
    bound=(sum(workloads)+max(workloads))/2
    usable=max(0.0,available-R["gate_scheduler_slack_seconds"])
    if bound>usable:reasons.append("projected_caps_exceed_remaining_budget")
    return {"accepted":not reasons,"rejection_reasons":reasons,"pilot_group":PILOT,
        "pilot_steps":GROUP_BY_NAME[PILOT]["count"],"pilot_hints":GROUP_BY_NAME[PILOT]["hints"],
        "pilot_elapsed_seconds":row.get("elapsed_seconds"),"pilot_peak_rss_kib":row.get("peak_rss_kib"),
        "pilot_audit_elapsed_seconds":audit.get("elapsed_seconds"),"pilot_audit_peak_rss_kib":audit.get("peak_rss_kib"),
        "parallelism":2,"calibration_factor":R["calibration_factor"],"actual_group_caps_seconds":caps,
        "per_group_audit_cap_seconds":R["group_audit_seconds"],"conservative_parallel_cap_bound_seconds":bound,
        "available_group_seconds":usable,"estimate_only":True,"kernel_result_inferred_from_timing":False}

def output_files_verified(out,row,source,expected_source_sha256,fresh):
    try:
        name=row["module"]
        need(name==source.stem,"Compiler module/source name differs")
        need(json.loads((out/"records"/(name+".json")).read_text())==row,"Compiler record differs from ledger")
        need(row.get("kernel_compile_success") is True and row.get("stopped_for") is None,
             "Compiler record is not successful")
        if fresh:
            need(row.get("scheduler_action")=="compile" and row.get("fresh_kernel_compilation_performed") is True
                and row.get("exit_code")==0,"Fresh compilation origin differs")
        else:
            need(row.get("scheduler_action")=="reused_verified" and row.get("fresh_kernel_compilation_performed") is False
                and row.get("exit_code") is None and row.get("command")==[]
                and row.get("prior_receipt_sha256")==U["receipt_sha256"]
                and row.get("olean_sha256")==U["olean_sha256"][name],"Reused compilation origin differs")
        need(row["source_sha256"]==expected_source_sha256==sha(source),"Compiler source snapshot changed")
        need(row["olean_sha256"]==sha(out/"build"/(name+".olean")),"Compiled object changed")
        need(row["stdout_sha256"]==sha(out/(name+".jsonl")) and
            row["stderr_sha256"]==sha(out/(name+".stderr.log")),"Compiler diagnostics changed")
        messages,bad=B.parse_messages(out/(name+".jsonl"))
        need(not bad and not any(m.get("severity")=="error" for m in messages)
            and row.get("compiler_errors")==[] and row.get("json_parse_error_lines")==[],
            "Successful compiler has diagnostic errors")
        return True
    except (KeyError,ValueError,TypeError,OSError):return False

def collect_coverage(out,ledger):
    required=names_of(MODULES);required_set=set(required)
    inventory=out/"required-declarations.txt"
    inventory_valid=(inventory.is_file() and sha(inventory)==C["audit_policy"]["required_declaration_inventory_sha256"]
        and inventory.read_bytes()==("\n".join(required)+"\n").encode())
    rows={r["module"]:r for r in ledger.get("modules",[])}
    audits={r["module"]:r for r in ledger.get("group_audits",[])}
    shards={r["module"]:r for r in ledger.get("shards",[])}
    observed={};valid_groups=[];invalid_groups=[];summaries=[];report_total=0
    for name in GROUPS:
        try:
            index=shards[name];path=out/index["path"]
            need(path.stat().st_size==index["bytes"]<=R["maximum_group_receipt_bytes"] and sha(path)==index["sha256"],
                "Shard receipt bytes changed")
            saved=json.loads(path.read_text());row=rows[name];audit=audits[audit_name(name)]
            need(saved["module"]==name and saved["group"]==GROUP_BY_NAME[name]
                and saved["required_declarations"]==BY_NAME[name]["declarations"],"Shard declaration inventory changed")
            for item,record in ((saved["compiler_record"],row),(saved["audit_record"],audit)):
                p=out/item["path"]
                need(p.stat().st_size==item["bytes"] and sha(p)==item["sha256"]
                    and json.loads(p.read_text())==record,"Shard compiler record changed")
            expected_audit_source=B.audit_source({"modules":[BY_NAME[name]]}).encode()
            need(output_files_verified(out,row,out/"source"/(name+".lean"),BY_NAME[name]["sha256"],True),
                "Group output/source/object/diagnostic binding failed")
            need(output_files_verified(out,audit,out/(audit_name(name)+".lean"),sha_bytes(expected_audit_source),True),
                "Group audit output/source/object/diagnostic binding failed")
            actual,duplicates,bad,errors=read_reports(out/(audit_name(name)+".jsonl"))
            need(actual==saved["axioms"] and duplicates==saved["duplicate_axiom_reports"]
                and bad==saved["audit_json_parse_error_lines"] and bool(errors)==saved["audit_has_compiler_errors"],
                "Shard raw audit differs")
            need(set(actual)==set(BY_NAME[name]["declarations"]) and not duplicates and not bad and not errors
                and all(set(a)<=B.ALLOWED_AXIOMS for a in actual.values()),"Incomplete or disallowed group audit")
            need(saved["group_check_passed"] is True and index["group_check_passed"] is True
                and row.get("kernel_compile_success") is True and audit.get("kernel_compile_success") is True
                and row.get("exit_code")==audit.get("exit_code")==0
                and row.get("source_sha256")==BY_NAME[name]["sha256"]
                and saved["module_source_sha256"]==BY_NAME[name]["sha256"]
                and saved["module_olean_sha256"]==row["olean_sha256"]
                and row["olean_sha256"]==sha(out/"build"/(name+".olean"))
                and audit["olean_sha256"]==sha(out/"build"/(audit_name(name)+".olean")),
                "Unsuccessful group compilation or audit")
            for record in (row,audit):
                need(record["stdout_sha256"]==sha(out/(record["module"]+".jsonl"))
                    and record["stderr_sha256"]==sha(out/(record["module"]+".stderr.log")),
                    "Group diagnostic bytes changed")
            valid_groups.append(name);summaries.append(index);report_total+=len(actual)
            for d,axioms in actual.items():observed.setdefault(d,[]).append({"scope":name,"axioms":axioms})
        except (KeyError,ValueError,TypeError,OSError) as error:
            invalid_groups.append({"module":name,"reason":str(error)})
    reports,duplicates,bad,errors=read_reports(out/"A214294IndependentHelperAudit.jsonl")
    expected_final=ledger.get("final_audit_theorem_names",[])
    final=ledger.get("audit",{})
    actual_final_scope=final_scope(ledger.get("final_audit_module_names",[]))
    expected_final_source=B.audit_source({"modules":actual_final_scope}).encode()
    final_ok=(ledger.get("final_audit_module_names")==[m["name"] for m in actual_final_scope]
        and expected_final==names_of(actual_final_scope)
        and output_files_verified(out,final,out/"A214294IndependentHelperAudit.lean",sha_bytes(expected_final_source),True)
        and ledger.get("audit_source_sha256")==sha_bytes(expected_final_source)
        and set(reports)==set(expected_final) and not duplicates and not bad and not errors
        and all(set(a)<=B.ALLOWED_AXIOMS for a in reports.values()))
    if final_ok:
        report_total+=len(reports)
        for d,axioms in reports.items():observed.setdefault(d,[]).append({"scope":"final","axioms":axioms})
    unexpected=sorted(set(observed)-required_set)
    repeated=sorted(d for d,x in observed.items() if len(x)>1)
    allowed_repeat={BY_NAME[n]["declarations"][-1] for n in valid_groups}
    repeats_ok=set(repeated)<=allowed_repeat and all(len(observed[d])==2 for d in repeated)
    unique=set(observed)
    complete=(inventory_valid and len(valid_groups)==78 and not invalid_groups and final_ok and
        expected_final==C["audit_policy"]["final_declarations"] and unique==required_set
        and not unexpected and repeats_ok and len(repeated)==78 and report_total==20005)
    coverage={"kind":"complete_declared_theorem_audit_coverage","required_unique_count":19927,
        "required_inventory_file":"required-declarations.txt",
        "required_inventory_sha256":C["audit_policy"]["required_declaration_inventory_sha256"],
        "required_inventory_bytes_verified":bool(inventory_valid),
        "observed_unique_count":len(unique),"observed_raw_report_count":report_total,
        "observed_unique_names":sorted(unique),"missing_names":sorted(required_set-unique),
        "unexpected_names":unexpected,"repeated_names_across_scopes":repeated,
        "repeated_group_summaries_expected":78,"repeat_scope_valid":repeats_ok,
        "valid_groups":valid_groups,"invalid_groups":invalid_groups,
        "final_audit_passed":bool(final_ok),"final_audit_report_count":len(reports),
        "complete_coverage_passed":bool(complete),"official_checked":False}
    B.save(out/"audit-coverage.json",coverage)
    return coverage,reports,summaries

def compile_helpers(args):
    packet,formal,out,prior=map(lambda x:Path(x).resolve(),(args.packet,args.formal,args.output,args.reuse))
    budget=args.budget_seconds
    need(240<budget<=R["global_seconds"],"Compiler budget outside fixed bounds")
    deadline=time.monotonic()+budget
    assembly_deadline=deadline-R["audit_reserve_seconds"]
    group_deadline=assembly_deadline-R["assembly_reserve_seconds"]
    request(packet);inherited,old=verify_inherited(packet,prior)
    manifest,heads=B.formal_bindings(formal,dependencies=True)
    validation=json.loads((out/"source-validation.json").read_text())
    need(sha(formal/B.STAGED)==B.PINS["statement_sha256"]
        and sha(formal/"lakefile.toml")==validation["formal_lakefile_staged_sha256"],"Staged formal input changed")
    need(validation["request_sha256"]==REQUEST_SHA and
        validation["atomic_driver_sha256"]==sha(packet/"run_full_atomic.py"),"Driver/request changed")
    version=subprocess.check_output([args.lean,"--version"],text=True,timeout=15).strip()
    need("version 4.33.1," in version and ("commit "+B.PINS["lean_commit"]+",") in version,"Lean version differs")
    for folder in ("build","records","shard-receipts"):(out/folder).mkdir(parents=True,exist_ok=False)
    paths=[out/"build",formal/".lake/build/lib/lean"]+[
        formal/".lake/packages"/p["name"]/".lake/build/lib/lean" for p in manifest["packages"]]
    env=dict(os.environ,LEAN_PATH=":".join(map(str,paths)),LEAN_ABORT_ON_PANIC="1")
    ledger={"started_utc":B.stamp(),"research_helpers_only":True,"official_checked":False,
        "full_root_accepted":False,"lean_version":version,"dependency_heads":heads,
        "runtime_pins_verified":True,"source_hashes_verified":True,
        "statement_compilation_required":False,"statement_olean_sha256":None,
        "absolute_compile_budget_seconds":budget,"configured_max_compile_budget_seconds":R["global_seconds"],
        "audit_reserve_seconds":R["audit_reserve_seconds"],"assembly_reserve_seconds":R["assembly_reserve_seconds"],
        "parallel_proof_groups":2,"per_group_audit_seconds":R["group_audit_seconds"],
        "process_rss_abort_kib":R["process_rss_abort_kib"],"inherited_validation":inherited,"reuse_origin":U,
        "modules":[],"group_audits":[],"shards":[],"all_required_modules_verified":False,
        "all_group_audits_verified":False,"diagnostic_continuation":True}
    records={};audits={};shards={}
    def record(row):
        records[row["module"]]=row
        ledger["modules"]=[records[n] for n in NAMES if n in records]
        record_file(out,row);B.save(out/"compile-ledger.json",ledger)
        print(json.dumps(row),flush=True)
    def bundle(value):
        name=value["module"]["module"]
        audits[name]=value["audit"];shards[name]=value["shard"]
        ledger["group_audits"]=[audits[n] for n in GROUPS if n in audits]
        ledger["shards"]=[shards[n] for n in GROUPS if n in shards]
        record(value["module"])
        print(json.dumps({"group_audit":value["audit"],"shard":value["shard"]}),flush=True)
    for name in INHERITED:record(inherited_row(name,old[name],prior,out))
    pilot=safe_group_job(args.lean,packet,out,env,PILOT,R["pilot_seconds"],group_deadline)
    bundle(pilot)
    plan=plan_groups(pilot,group_deadline-time.monotonic())
    ledger["pilot_plan"]=plan;B.save(out/"pilot-plan.json",plan);B.save(out/"compile-ledger.json",ledger)
    print(json.dumps({"pilot_plan":plan}),flush=True)
    remaining=[n for n in GROUPS if n!=PILOT]
    if plan["accepted"]:
        with ThreadPoolExecutor(max_workers=2) as pool:
            futures={pool.submit(safe_group_job,args.lean,packet,out,env,name,
                plan["actual_group_caps_seconds"][name],group_deadline):name
                for name in sorted(remaining,key=lambda n:GROUP_BY_NAME[n]["hints"],reverse=True)}
            for future in as_completed(futures):bundle(future.result())
    else:
        for name in remaining:bundle(safe_group_job(args.lean,packet,out,env,name,
            R["maximum_group_seconds"],group_deadline,"pilot_or_resource_gate_rejected"))
    failed=[n for n in GROUPS if shards[n]["group_check_passed"] is not True]
    root=BY_NAME[ROOT]
    if failed:row=B.skipped_module(ROOT,packet/root["source"],out,"failed_group_audit_dependencies",failed)
    elif time.monotonic()>=assembly_deadline:row=B.skipped_module(ROOT,packet/root["source"],out,"assembly_deadline_exhausted")
    else:row=compile_one(args.lean,ROOT,packet/root["source"],out,env,R["assembly_reserve_seconds"],assembly_deadline)
    record(row)
    success={n for n,r in records.items() if r.get("kernel_compile_success") is True}
    ledger["all_required_modules_verified"]=success==set(NAMES) and len(records)==87
    ledger["all_group_audits_verified"]=not failed
    allowed_scope=set(INHERITED)|{n for n in GROUPS if shards[n]["group_check_passed"] is True}
    if records[ROOT].get("kernel_compile_success") is True:allowed_scope.add(ROOT)
    scope=final_scope(allowed_scope)
    ledger["final_audit_scope"]="all_final_summaries_and_dependencies" if allowed_scope==set(NAMES) else "successful_groups_and_dependencies_only"
    ledger["final_audit_module_names"]=[m["name"] for m in scope]
    ledger["final_audit_theorem_names"]=names_of(scope)
    audit=out/"A214294IndependentHelperAudit.lean";audit.write_text(B.audit_source({"modules":scope}))
    ledger["audit_source_sha256"]=sha(audit);B.save(out/"compile-ledger.json",ledger)
    if time.monotonic()>=deadline:
        audit_row=B.skipped_module("A214294IndependentHelperAudit",audit,out,"audit_deadline_exhausted")
    else:audit_row=compile_one(args.lean,"A214294IndependentHelperAudit",audit,out,env,R["audit_reserve_seconds"],deadline)
    ledger["audit"]=audit_row;record_file(out,audit_row)
    coverage,_,_=collect_coverage(out,ledger)
    ledger["complete_audit_coverage_passed"]=coverage["complete_coverage_passed"]
    ledger["audit_coverage_sha256"]=sha(out/"audit-coverage.json")
    ledger["finished_utc"]=B.stamp();B.save(out/"compile-ledger.json",ledger)
    if not (ledger["all_required_modules_verified"] and ledger["all_group_audits_verified"] and
            coverage["complete_coverage_passed"]):raise SystemExit(1)

def postcheck(args):
    B.postcheck(args)
    packet,prior,out = map(lambda x:Path(x).resolve(),(args.packet,args.reuse,args.results))
    inherited,_ = verify_inherited(packet,prior)
    need(inherited == json.loads((out/"reuse-validation.json").read_text()),"Inherited validation changed")
    validation = json.loads((out/"source-validation.json").read_text())
    for file,key in (("run_full_atomic.py","atomic_driver_sha256"),("build_atomic_certificate.py","atomic_generator_sha256"),
                     ("fetch_previous.py","fetcher_sha256")):
        need(sha(packet/file) == validation[key],"Full runner source changed: "+file)
    for name in INHERITED:
        need(sha(out/"build"/(name+".olean")) == U["olean_sha256"][name],"Copied inherited object changed")
    result = json.loads((out/"post-validation.json").read_text())
    result["inherited_objects_unchanged"] = True
    result["atomic_driver_unchanged"] = True
    B.save(out/"post-validation.json",result)

def summarize(args):
    packet,out=map(lambda x:Path(x).resolve(),(args.packet,args.results))
    request(packet)
    def read(name):
        path=out/name
        return json.loads(path.read_text()) if path.is_file() else {}
    ledger=read("compile-ledger.json");validation=read("source-validation.json");integrity=read("post-validation.json")
    coverage,reports,shards=collect_coverage(out,ledger)
    rows=ledger.get("modules",[])
    source={m["name"]:m["sha256"] for m in MODULES}
    origins=(len(rows)==87 and [r.get("module") for r in rows]==NAMES and all(
        (r.get("scheduler_action")=="reused_verified" and r.get("fresh_kernel_compilation_performed") is False
            and r.get("exit_code") is None and r.get("command")==[] and r.get("elapsed_seconds")==0
            and r.get("prior_receipt_sha256")==U["receipt_sha256"]
            and r.get("olean_sha256")==U["olean_sha256"][r["module"]])
        if r["module"] in INHERITED else
        (r.get("scheduler_action")=="compile" and r.get("fresh_kernel_compilation_performed") is True
            and r.get("exit_code")==0 and r.get("stopped_for") is None
            and r.get("compiler_errors")==[] and r.get("json_parse_error_lines")==[])
        for r in rows))
    output_files_passed=(len(rows)==87 and all(output_files_verified(out,r,
        out/"source"/(r["module"]+".lean"),source.get(r["module"]),r["module"] not in INHERITED) for r in rows))
    compiled=(args.exit_code==0 and origins and output_files_passed and all(r.get("kernel_compile_success") is True and
        r.get("source_sha256")==source[r["module"]] for r in rows)
        and ledger.get("all_required_modules_verified") is True and ledger.get("all_group_audits_verified") is True
        and ledger.get("pilot_plan",{}).get("accepted") is True
        and ledger.get("audit",{}).get("kernel_compile_success") is True
        and ledger.get("final_audit_theorem_names")==C["audit_policy"]["final_declarations"])
    pinned=(validation.get("source_pins_passed") is True and validation.get("pins")==B.PINS
        and validation.get("helper_source_policy_passed") is True
        and validation.get("request_sha256")==REQUEST_SHA
        and validation.get("atomic_driver_sha256")==sha(packet/"run_full_atomic.py")
        and ledger.get("runtime_pins_verified") is True
        and ledger.get("dependency_heads",{}).get("mathlib")==B.PINS["mathlib_commit"]
        and integrity.get("all_inputs_unchanged") is True and integrity.get("inherited_objects_unchanged") is True
        and integrity.get("atomic_driver_unchanged") is True)
    allowed=coverage["complete_coverage_passed"]
    passed=bool(compiled and pinned and allowed)
    def identity(name):
        p=out/name
        return {"path":name,"bytes":p.stat().st_size,"sha256":sha(p)} if p.is_file() else None
    receipt={"kind":"independent_concrete_catalog_refutation_with_complete_sharded_audits",
        "receipt_schema":"complete_sharded_catalog_refutation_audits_v1","created_utc":B.stamp(),
        "target":"oeis-a214294","research_helpers_only":True,"official_checked":False,
        "official_tools_check_sh_run":False,"full_root_accepted":False,"publication_ready":False,
        "packet_kind":C["packet_kind"],"packet_revision":1,"module_count":87,
        "theorem_count":19927,"new_theorem_count":19915,"dependency_theorem_count":12,
        "inherited_module_count":8,"fresh_module_count":79,"inherited_modules_are_fresh_compilations":False,
        "group_audit_module_count":78,"final_audit_module_count":1,
        "kernel_compile_success":bool(compiled),"all_compiled_output_files_verified":bool(output_files_passed),
        "axioms_allowed":bool(allowed),"pinned_inputs_verified":bool(pinned),
        "helper_check_passed":passed,"concrete_catalog_refutation_kernel_checked":passed,
        "checked_positive_additions":19836 if passed else None,"checked_group_count":78 if passed else None,
        "full_catalog_statement":"Packing35.CatalogRupCore.Impossible Packing35.CatalogRupReview.catalogDB 56519",
        "exit_code":args.exit_code,"pins":B.PINS,"request_sha256":REQUEST_SHA,
        "evidence_commit":validation.get("evidence_commit"),"source_sha256":source,
        "compile_ledger_file":identity("compile-ledger.json"),
        "declaration_inventory_file":identity("required-declarations.txt"),
        "complete_audit_coverage_file":identity("audit-coverage.json"),
        "complete_audit_coverage_passed":coverage["complete_coverage_passed"],
        "required_unique_axiom_report_count":19927,
        "observed_unique_axiom_report_count":coverage["observed_unique_count"],
        "observed_raw_axiom_report_count":coverage["observed_raw_report_count"],
        "missing_declaration_count":len(coverage["missing_names"]),
        "unexpected_declaration_count":len(coverage["unexpected_names"]),
        "repeated_group_summary_reports_expected":78,
        "repeated_group_summary_reports_observed":len(coverage["repeated_names_across_scopes"]),
        "repeat_scope_valid":coverage["repeat_scope_valid"],
        "group_audit_receipts":shards,"successful_group_audits":len(coverage["valid_groups"]),
        "invalid_group_audits":coverage["invalid_groups"],
        "final_axioms":reports,"final_axioms_scope":ledger.get("final_audit_scope","not_run"),
        "final_audit_report_count":len(reports),"required_final_audit_report_count":91,
        "final_audit_source_sha256":ledger.get("audit_source_sha256"),
        "final_audit_record_file":identity("records/A214294IndependentHelperAudit.json"),
        "pilot_plan":ledger.get("pilot_plan",{}),"reuse_specification":U,
        "diagnostic_failed_modules":[r["module"] for r in rows if r.get("scheduler_action") in ("compile","runner_error")
            and r.get("kernel_compile_success") is not True],
        "diagnostic_skipped_modules":[r["module"] for r in rows if r.get("scheduler_action")=="skip"],
        "limitations":["Every declared theorem is audited; group audits are preserved as complete named shards.",
            "The final axiom map covers the final root, every group summary, and inherited declarations.",
            "The full inventory and missing names are in hash-bound artifacts, never silently truncated.",
            "Eight inherited modules are reused_verified and are not newly compiled.",
            "Concrete catalog CNF refutation only; physical packing and official target acceptance remain separate."]}
    raw=(json.dumps(receipt,indent=2)+"\n").encode()
    need(len(raw)<=R["maximum_console_receipt_bytes"],"Complete receipt exceeds unchanged console limit")
    (out/"research-helper-receipt.json").write_bytes(raw)
    print(raw.decode(),end="")
    return 0 if passed else 1

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    commands=parser.add_subparsers(dest="mode",required=True)
    prepare_parser=commands.add_parser("prepare")
    for name in ("packet","original","formal","canonical","results","reuse"):
        prepare_parser.add_argument("--"+name,required=True)
    compile_parser=commands.add_parser("compile")
    for name in ("packet","formal","output","lean","reuse"):
        compile_parser.add_argument("--"+name,required=True)
    compile_parser.add_argument("--budget-seconds",type=int,default=3000)
    post=commands.add_parser("postcheck")
    for name in ("packet","canonical","formal","results","reuse"):
        post.add_argument("--"+name,required=True)
    receipt=commands.add_parser("receipt")
    for name in ("packet","results"):receipt.add_argument("--"+name,required=True)
    receipt.add_argument("--exit-code",type=int,required=True)
    args=parser.parse_args()
    if args.mode=="prepare":prepare(args)
    elif args.mode=="compile":compile_helpers(args)
    elif args.mode=="postcheck":postcheck(args)
    else:return summarize(args)
    return 0
if __name__=="__main__":raise SystemExit(main())
