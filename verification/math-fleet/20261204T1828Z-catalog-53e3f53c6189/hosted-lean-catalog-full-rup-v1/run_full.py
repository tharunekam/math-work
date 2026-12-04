#!/usr/bin/env python3
"""Bounded complete catalog refutation using exactly verified inherited objects."""
from __future__ import annotations
import argparse, contextlib, hashlib, importlib.util, io, json, math, os, re, shutil
import signal, subprocess, time
from concurrent.futures import ThreadPoolExecutor, as_completed
from datetime import datetime, timezone, timedelta
from pathlib import Path

HERE = Path(__file__).resolve().parent
BASE_SHA = "daa9b5b06d4d2c15a3ca5ebcd49f7830bce86c141c355a10fbbe700ab97119f6"
REQUEST_SHA = "6689fa3c4adc0cdc0e7cb57963d2d575f0e6edb052a8ac0a51cc94bd1fcac68f"
def need(ok, message):
    if not ok: raise ValueError(message)
def sha(path): return hashlib.sha256(Path(path).read_bytes()).hexdigest()
need(sha(HERE / "run_hosted.py") == BASE_SHA, "Pinned base runner changed")
need(sha(HERE / "helper-request.json") == REQUEST_SHA, "Pinned full request changed")
spec = importlib.util.spec_from_file_location("pinned_probe_runner", HERE / "run_hosted.py")
B = importlib.util.module_from_spec(spec)
spec.loader.exec_module(B)
C = json.loads((HERE / "helper-request.json").read_text())
need(C["pins"] == B.PINS and C["total_theorem_count"] == 92, "Runtime or theorem scope changed")
MODULES = C["modules"]
NAMES = [m["name"] for m in MODULES]
BY_NAME = {m["name"]:m for m in MODULES}
R = C["resource_policy"]
U = C["reuse"]
INHERITED = U["module_names"]
GROUPS = [g["module"] for g in C["proof_groups"]]
HINTS = {g["module"]:g["hints"] for g in C["proof_groups"]}
B.MODULES = NAMES
B.MODULE_HASHES = {m["name"]:m["sha256"] for m in MODULES}
B.MODULE_IMPORTS = {m["name"]:m["imports"] for m in MODULES}
B.PACKET_KIND = C["packet_kind"]
B.PACKET_REVISION = C["packet_revision"]
B.THEOREM_COUNT = 92
B.NEW_THEOREM_COUNT = 80
B.DEPENDENCY_THEOREM_COUNT = 12
B.ORIGINAL_MODULES = []
B.MODULE_SECONDS = R["module_seconds"]
B.AUDIT_SECONDS = R["audit_reserve_seconds"]
B.COMPILE_SECONDS = R["global_seconds"]

def request(packet):
    need(sha(packet / "helper-request.json") == REQUEST_SHA, "Request changed")
    need(sha(packet / "run_hosted.py") == BASE_SHA, "Base runner changed")
    for key in ("official_checked","full_root_accepted","publication_ready",
                "full_catalog_refutation_kernel_checked"):
        need(C[key] is False, "Official/full acceptance markers changed")
    need(C["research_helpers_only"] is True, "Helper scope changed")
    generation = C["generation"]
    need(sha(packet / "build_certificate.py") == generation["base_generator_sha256"],
         "Base generator changed")
    need(sha(packet / "build_full_certificate.py") == generation["full_generator_sha256"],
         "Full generator changed")
    actual = json.loads((packet / "reference/generated-manifest.json").read_text())
    need(actual == generation["manifest"], "Generated source or trace manifest changed")
    need(actual["mode"] == "all_with_pilot" and actual["kernel_checked"] is False,
         "Generator scope changed")
    need(actual["ordered_modules"] == NAMES and len(NAMES) == 20, "Module inventory changed")
    need(len(actual["chunks"]) == 78 and sum(c["count"] for c in actual["chunks"]) == 19836,
         "Incomplete positive trace coverage")
    loaded = {"Std.Sat.CNF","Mathlib.Data.Nat.Bitwise"}
    declarations = []
    for module in MODULES:
        name = module["name"]
        need(module["source"] == "derived/" + name + ".lean", "Unexpected source path")
        path = packet / module["source"]
        need(path.stat().st_size == module["bytes"] and sha(path) == module["sha256"],
             "Source bytes changed: " + name)
        policy = B.source_policy(path)
        imports = re.findall(r"^import\s+(\S+)\s*$", B.lean_code(path.read_text()), re.M)
        need(imports == module["imports"] and set(imports) <= loaded,
             "Import inventory or order changed: " + name)
        need(module["local_imports"] == [x for x in imports if x in NAMES],
             "Local dependency inventory changed")
        need(policy["declared_theorems"] == module["declarations"],
             "Theorem inventory changed: " + name)
        need(module["execution_kind"] ==
             ("reused_verified" if name in INHERITED else "fresh_compile"),
             "Compilation-origin label changed")
        declarations += module["declarations"]
        loaded.add(name)
    need(len(declarations) == len(set(declarations)) == 92, "Expected every declared theorem")
    need(sha(packet / "reference/pinned-statement.lean") == B.PINS["statement_sha256"],
         "Reference statement changed")
    need(sha(packet / "reference/lake-manifest.json") == B.PINS["manifest_sha256"],
         "Reference manifest changed")
    need(sha(packet / "reference/passed-probe-artifact-integrity.json") ==
         U["reference_integrity_sha256"], "Prior integrity reference changed")
    need(sha(packet / "reference/passed-probe-receipt.json") == U["receipt_sha256"],
         "Prior receipt reference changed")
    return C
B.request = request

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
    for name in ("run_full.py","build_full_certificate.py","fetch_previous.py"):
        shutil.copyfile(packet / name, out / name)
    validation = json.loads((out / "source-validation.json").read_text())
    validation.update(full_driver_sha256=sha(packet / "run_full.py"),
        full_generator_sha256=sha(packet / "build_full_certificate.py"),
        fetcher_sha256=sha(packet / "fetch_previous.py"),inherited_modules_reused_verified=True,
        scope="Concrete catalog CNF refutation only; inherited objects are not freshly compiled.")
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
        "compiler_errors":errors,"json_parse_error_lines":bad,"process_id":pid,"peak_rss_kib":rss,
        "cgroup_memory_events_before":before,"cgroup_memory_events_after":after}
    if ok: row["olean_sha256"] = sha(obj)
    elif obj.exists():
        row["unaccepted_object_sha256"] = sha(obj)
        obj.rename(out / (name + ".unaccepted.olean"))
    return row

def plan_groups(pilot, available):
    caps, reasons = {}, []
    for name in GROUPS:
        estimate = math.ceil(R["group_startup_margin_seconds"]+
            R["calibration_factor"]*pilot["elapsed_seconds"]*HINTS[name]/35674)
        cap = max(R["minimum_group_seconds"],estimate)
        if cap > R["maximum_group_seconds"]: reasons.append("group_hard_cap:"+name)
        caps[name] = min(cap,R["maximum_group_seconds"])
    bound = (sum(caps.values())+max(caps.values()))/2
    available = max(0.0,available-R["gate_scheduler_slack_seconds"])
    if pilot.get("peak_rss_kib") is None or pilot["peak_rss_kib"] > R["pilot_peak_rss_limit_kib"]:
        reasons.append("pilot_memory_measurement_missing_or_too_large")
    if bound > available: reasons.append("projected_caps_exceed_remaining_budget")
    return {"accepted":not reasons,"rejection_reasons":reasons,
        "pilot_steps":256,"pilot_hints":35674,"pilot_elapsed_seconds":pilot["elapsed_seconds"],
        "pilot_peak_rss_kib":pilot.get("peak_rss_kib"),"parallelism":2,
        "calibration_factor":R["calibration_factor"],"actual_group_caps_seconds":caps,
        "conservative_parallel_cap_bound_seconds":bound,"available_group_seconds":available,
        "estimate_only":True,"kernel_result_inferred_from_timing":False}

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

def group_results(lean, packet, out, env, caps, deadline):
    def run(name):
        source = packet / BY_NAME[name]["source"]
        if time.monotonic() >= deadline:
            return B.skipped_module(name,source,out,"group_deadline_exhausted")
        if shutil.disk_usage(out).free < B.RESERVE_BYTES:
            return B.skipped_module(name,source,out,"disk_reserve")
        row = compile_one(lean,name,source,out,env,caps[name],deadline)
        row["local_imports"] = BY_NAME[name]["local_imports"]
        return row
    with ThreadPoolExecutor(max_workers=2) as pool:
        futures = {pool.submit(run,name):name for name in sorted(GROUPS,key=HINTS.get,reverse=True)}
        for future in as_completed(futures):
            name = futures[future]
            try: yield future.result()
            except Exception as error:
                log,err = out/(name+".jsonl"),out/(name+".stderr.log")
                if not log.exists(): log.write_text("")
                with err.open("a") as stream: stream.write("Runner exception: "+repr(error)+"\n")
                yield {"module":name,"command":[],"timeout_seconds":caps[name],
                    "elapsed_seconds":None,"exit_code":None,"stopped_for":"runner_exception",
                    "scheduler_action":"compile_error","kernel_compile_success":False,
                    "fresh_kernel_compilation_performed":None,"runner_exception":repr(error),
                    "source_sha256":BY_NAME[name]["sha256"],"stdout_sha256":sha(log),
                    "stderr_sha256":sha(err),"compiler_errors":[],"json_parse_error_lines":[]}

def compile_helpers(args):
    packet,formal,out,prior = map(lambda x:Path(x).resolve(),
        (args.packet,args.formal,args.output,args.reuse))
    budget = args.budget_seconds
    need(240 < budget <= R["global_seconds"],"Actual compiler budget outside fixed bounds")
    deadline = time.monotonic()+budget
    assembly_deadline = deadline-R["audit_reserve_seconds"]
    group_deadline = assembly_deadline-R["assembly_reserve_seconds"]
    request(packet)
    inherited,old = verify_inherited(packet,prior)
    manifest,heads = B.formal_bindings(formal,dependencies=True)
    validation = json.loads((out/"source-validation.json").read_text())
    need(sha(formal/B.STAGED) == B.PINS["statement_sha256"],"Staged statement changed")
    need(sha(formal/"lakefile.toml") == validation["formal_lakefile_staged_sha256"],
         "Staged Lake configuration changed")
    need(validation["request_sha256"] == REQUEST_SHA and
         validation["full_driver_sha256"] == sha(packet/"run_full.py"),"Driver or request changed")
    version = subprocess.check_output([args.lean,"--version"],text=True,timeout=15).strip()
    need("version 4.33.1," in version and ("commit "+B.PINS["lean_commit"]+",") in version,
         "Compiler release mismatch")
    (out/"build").mkdir(parents=True,exist_ok=False)
    paths = [out/"build",formal/".lake/build/lib/lean"]
    paths += [formal/".lake/packages"/p["name"]/".lake/build/lib/lean" for p in manifest["packages"]]
    env = dict(os.environ,LEAN_PATH=":".join(map(str,paths)),LEAN_ABORT_ON_PANIC="1")
    ledger = {"started_utc":B.stamp(),"research_helpers_only":True,"official_checked":False,
        "full_root_accepted":False,"lean_version":version,"dependency_heads":heads,
        "runtime_pins_verified":True,"source_hashes_verified":True,
        "statement_compilation_required":False,"statement_olean_sha256":None,
        "absolute_compile_budget_seconds":budget,"configured_max_compile_budget_seconds":2700,
        "audit_reserve_seconds":120,"assembly_reserve_seconds":120,"parallel_proof_groups":2,
        "inherited_validation":inherited,"reuse_origin":U,"modules":[],
        "all_required_modules_verified":False,"diagnostic_continuation":True}
    records = {}
    def record(row):
        records[row["module"]] = row
        ledger["modules"] = [records[n] for n in NAMES if n in records]
        B.save(out/"compile-ledger.json",ledger)
        print(json.dumps(row),flush=True)
    for name in INHERITED: record(inherited_row(name,old[name],prior,out))
    pilot = compile_one(args.lean,"CatalogPilot35",packet/BY_NAME["CatalogPilot35"]["source"],
                        out,env,R["pilot_seconds"],group_deadline)
    record(pilot)
    plan = (plan_groups(pilot,group_deadline-time.monotonic()) if pilot["kernel_compile_success"]
            else {"accepted":False,"rejection_reasons":["pilot_kernel_compilation_failed"],
                  "kernel_result_inferred_from_timing":False})
    ledger["pilot_plan"] = plan
    B.save(out/"pilot-plan.json",plan)
    B.save(out/"compile-ledger.json",ledger)
    print(json.dumps({"pilot_plan":plan}),flush=True)
    if plan["accepted"]:
        for row in group_results(args.lean,packet,out,env,plan["actual_group_caps_seconds"],group_deadline):
            record(row)
    else:
        for name in GROUPS:
            record(B.skipped_module(name,packet/BY_NAME[name]["source"],out,
                                   "pilot_or_resource_gate_rejected",["CatalogPilot35"]))
    failed = [n for n in GROUPS if records[n]["kernel_compile_success"] is not True]
    root = BY_NAME["CatalogRefutation35"]
    if failed:
        row = B.skipped_module(root["name"],packet/root["source"],out,"failed_local_dependencies",failed)
    elif time.monotonic() >= assembly_deadline:
        row = B.skipped_module(root["name"],packet/root["source"],out,"assembly_deadline_exhausted")
    else:
        row = compile_one(args.lean,root["name"],packet/root["source"],out,env,120,assembly_deadline)
    record(row)
    success = {row["module"] for row in ledger["modules"] if row["kernel_compile_success"] is True}
    ledger["all_required_modules_verified"] = success == set(NAMES) and len(records) == len(NAMES)
    scope = [m for m in MODULES if m["name"] in success]
    ledger["audit_scope"] = "all_modules" if ledger["all_required_modules_verified"] else "successful_modules_only"
    ledger["audit_module_names"] = [m["name"] for m in scope]
    ledger["audit_theorem_names"] = [d for m in scope for d in m["declarations"]]
    audit = out/"A214294IndependentHelperAudit.lean"
    audit.write_text(B.audit_source({"modules":scope}))
    ledger["audit_source_sha256"] = sha(audit)
    B.save(out/"compile-ledger.json",ledger)
    if time.monotonic() >= deadline:
        audit_row = B.skipped_module("A214294IndependentHelperAudit",audit,out,"audit_deadline_exhausted")
    elif shutil.disk_usage(out).free < B.RESERVE_BYTES:
        audit_row = B.skipped_module("A214294IndependentHelperAudit",audit,out,"disk_reserve")
    else:
        audit_row = compile_one(args.lean,"A214294IndependentHelperAudit",audit,out,env,120,deadline)
    ledger["audit"] = audit_row
    ledger["finished_utc"] = B.stamp()
    B.save(out/"compile-ledger.json",ledger)
    if not ledger["all_required_modules_verified"] or not audit_row["kernel_compile_success"]:
        raise SystemExit(1)

def postcheck(args):
    B.postcheck(args)
    packet,prior,out = map(lambda x:Path(x).resolve(),(args.packet,args.reuse,args.results))
    inherited,_ = verify_inherited(packet,prior)
    need(inherited == json.loads((out/"reuse-validation.json").read_text()),"Inherited validation changed")
    validation = json.loads((out/"source-validation.json").read_text())
    for file,key in (("run_full.py","full_driver_sha256"),("build_full_certificate.py","full_generator_sha256"),
                     ("fetch_previous.py","fetcher_sha256")):
        need(sha(packet/file) == validation[key],"Full runner source changed: "+file)
    for name in INHERITED:
        need(sha(out/"build"/(name+".olean")) == U["olean_sha256"][name],"Copied inherited object changed")
    result = json.loads((out/"post-validation.json").read_text())
    result["inherited_objects_unchanged"] = True
    result["full_driver_unchanged"] = True
    B.save(out/"post-validation.json",result)

def summarize(args):
    packet,out = map(lambda x:Path(x).resolve(),(args.packet,args.results))
    request(packet)
    def read(name):
        p=out/name
        return json.loads(p.read_text()) if p.is_file() else {}
    ledger,validation,integrity = read("compile-ledger.json"),read("source-validation.json"),read("post-validation.json")
    names = [d for m in MODULES for d in m["declarations"]]
    messages,bad = B.parse_messages(out/"A214294IndependentHelperAudit.jsonl")
    reports,duplicates = {},[]
    for name in names:
        pattern = re.compile(r"^'"+re.escape(name)+r"' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$")
        for message in messages:
            match=pattern.fullmatch(str(message.get("data","")).strip())
            if match:
                if name in reports: duplicates.append(name)
                reports[name]=[] if match.group(1) is None else [x.strip() for x in match.group(1).split(",") if x.strip()]
    rows=ledger.get("modules",[])
    compiled=(args.exit_code==0 and [r.get("module") for r in rows]==NAMES and
        all(r.get("kernel_compile_success") is True and
            r.get("source_sha256")==BY_NAME[r["module"]]["sha256"] for r in rows) and
        ledger.get("all_required_modules_verified") is True and ledger.get("audit_scope")=="all_modules" and
        ledger.get("audit_module_names")==NAMES and ledger.get("audit_theorem_names")==names and
        ledger.get("audit",{}).get("kernel_compile_success") is True and not bad and
        not any(m.get("severity")=="error" for m in messages))
    origins=(len(rows)==20 and
        all((r.get("scheduler_action")=="reused_verified" and
             r.get("fresh_kernel_compilation_performed") is False and
             r.get("prior_receipt_sha256")==U["receipt_sha256"] and
             r.get("olean_sha256")==U["olean_sha256"][r["module"]])
            if r["module"] in INHERITED else
            (r.get("scheduler_action")=="compile" and r.get("fresh_kernel_compilation_performed") is True)
            for r in rows) and ledger.get("pilot_plan",{}).get("accepted") is True and
        ledger.get("inherited_validation",{}).get("status")=="reused_verified")
    allowed=(set(reports)==set(names) and not duplicates and
             all(set(axioms)<=B.ALLOWED_AXIOMS for axioms in reports.values()))
    pinned=(validation.get("source_pins_passed") is True and validation.get("pins")==B.PINS and
        validation.get("helper_source_policy_passed") is True and
        validation.get("request_sha256")==REQUEST_SHA and
        validation.get("full_driver_sha256")==sha(packet/"run_full.py") and
        ledger.get("runtime_pins_verified") is True and
        ledger.get("dependency_heads",{}).get("mathlib")==B.PINS["mathlib_commit"] and
        integrity.get("all_inputs_unchanged") is True and
        integrity.get("inherited_objects_unchanged") is True and integrity.get("full_driver_unchanged") is True)
    passed=bool(compiled and origins and allowed and pinned)
    receipt={"kind":"independent_concrete_catalog_refutation","created_utc":B.stamp(),
        "target":"oeis-a214294","research_helpers_only":True,"official_checked":False,
        "official_tools_check_sh_run":False,"full_root_accepted":False,"publication_ready":False,
        "packet_kind":C["packet_kind"],"packet_revision":1,"module_count":20,"theorem_count":92,
        "new_theorem_count":80,"dependency_theorem_count":12,"inherited_module_count":8,
        "fresh_module_count":12,"inherited_modules_are_fresh_compilations":False,
        "kernel_compile_success":bool(compiled and origins),"axioms_allowed":bool(allowed),
        "pinned_inputs_verified":bool(pinned),"helper_check_passed":passed,
        "concrete_catalog_refutation_kernel_checked":passed,
        "checked_positive_additions":19836 if passed else None,"checked_chunk_count":78 if passed else None,
        "full_catalog_statement":"Packing35.CatalogRupCore.Impossible Packing35.CatalogRupReview.catalogDB 56519",
        "exit_code":args.exit_code,"pins":B.PINS,"axioms":reports,
        "missing_axiom_reports":sorted(set(names)-set(reports)),"duplicate_axiom_reports":duplicates,
        "audit_json_parse_error_lines":bad,"observed_axiom_report_count":len(reports),
        "diagnostic_audit_scope":ledger.get("audit_scope","not_run"),
        "diagnostic_fresh_compiled_modules":[r["module"] for r in rows if
            r.get("scheduler_action")=="compile" and r.get("kernel_compile_success") is True],
        "reused_verified_modules":[r["module"] for r in rows if r.get("scheduler_action")=="reused_verified"],
        "diagnostic_failed_modules":[r["module"] for r in rows if r.get("scheduler_action") in
            ("compile","compile_error") and r.get("kernel_compile_success") is not True],
        "diagnostic_skipped_modules":[r["module"] for r in rows if r.get("scheduler_action")=="skip"],
        "compile_ledger":ledger,"reuse_specification":U,"request_sha256":REQUEST_SHA,
        "evidence_commit":validation.get("evidence_commit"),"source_sha256":B.MODULE_HASHES,
        "limitations":["Eight inherited modules are reused_verified, not freshly compiled.",
            "This request concerns the concrete catalog CNF refutation only.",
            "Physical packing interpretation and the official A214294 target remain separate.",
            "A partial audit is not whole-request success; no publication or lease disposition is supplied."]}
    B.save(out/"research-helper-receipt.json",receipt)
    print(json.dumps(receipt,indent=2))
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
    compile_parser.add_argument("--budget-seconds",type=int,default=2700)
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
