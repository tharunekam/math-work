#!/usr/bin/env python3
"""Independently verify mixed-reuse RUP receipts and in-memory artifact bytes.

Receipt recovery preserves exact failed evidence. Acceptance additionally requires
the exact supported request, completed run/job identity, every current source and
log, all inherited source/object identities, and a fresh complete axiom audit.
This reader never executes the hosted runner or Lean.
"""
from __future__ import annotations
import argparse, base64, hashlib, io, json, math, re, stat, sys, zipfile
from datetime import datetime
from pathlib import Path, PurePosixPath

ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
AUDIT = "A214294IndependentHelperAudit"
REPOSITORY = "tharunekam/math-work"
BRANCH = "verification/math-fleet/20261204-c3333-53e3f53c6189"
PROFILES = {
 "6689fa3c4adc0cdc0e7cb57963d2d575f0e6edb052a8ac0a51cc94bd1fcac68f": {
  "scope":"full_refutation","manifest_sha256":"19cab9209d10f50e3640c8e02c43a0f7d2f833730fe23a022ac7f2c45c528460",
  "driver":"run_full.py","driver_key":"full_driver_sha256","generator":"build_full_certificate.py",
  "generator_key":"full_generator_sha256","post_key":"full_driver_unchanged",
  "workflow_path":".github/workflows/c3333-catalog-full-rup.yml",
  "workflow_name":"C3333 complete catalog RUP refutation","modules":20,"reports":92,"fresh":12},
 "f8bf9b0ca777933212f5796138d4264f39fcfe633f496abb5217fc2c230686e4": {
  "scope":"bounded_pilots","manifest_sha256":"8bcd4b7c92c4083cb3a9a70a39c3c75f0c76ec75933b764db49f50653fd1f1b7",
  "driver":"run_pilots.py","driver_key":"pilot_driver_sha256","generator":"build_pilots.py",
  "generator_key":"pilot_generator_sha256","post_key":"pilot_driver_unchanged",
  "workflow_path":".github/workflows/c3333-catalog-rup32-pilots.yml",
  "workflow_name":"C3333 bounded 32-step RUP pilots","modules":10,"reports":21,"fresh":2,"distinct_steps":256},
 "1e9f48b4867e3bd66f96a1f7191e2d851fad696492099a28cd7075a613370544": {
  "scope":"bounded_pilots","manifest_sha256":"7e591ff18c661240ffc8068b1087cf183b8044522d4234ad6f1f5001a12976cd",
  "driver":"run_pilots.py","driver_key":"pilot_driver_sha256","generator":"build_pilots.py",
  "generator_key":"pilot_generator_sha256","post_key":"pilot_driver_unchanged",
  "workflow_path":".github/workflows/c3333-catalog-atomic-pilots.yml",
  "workflow_name":"C3333 bounded atomic RUP pilots","modules":10,"reports":46,"fresh":2,"distinct_steps":33},
}

def require(ok, message):
    if not ok: raise ValueError(message)
def sha(data): return hashlib.sha256(data).hexdigest()
def duplicate_safe_pairs(pairs):
    value = {}
    for key, item in pairs:
        require(key not in value, "Duplicate JSON key: "+key)
        value[key] = item
    return value
def json_load(data):
    def bad(value): raise ValueError("Nonfinite JSON value: "+value)
    return json.loads(data,object_pairs_hook=duplicate_safe_pairs,parse_constant=bad)
def save_exact(path, data):
    require(not path.is_symlink(),"Output symlink prohibited")
    if path.exists(): require(path.read_bytes()==data,"Different output already exists: "+str(path))
    else: path.write_bytes(data)
def recover(log):
    text=log.decode("utf-8")
    prefix=r"(?:\d{4}-\d\d-\d\dT\d\d:\d\d:\d\d(?:\.\d+)?Z\s+)?"
    fields={}
    for name,pattern in {"SHA256":r"[0-9a-f]{64}","BYTES":r"[0-9]+",
                         "BASE64":r"[A-Za-z0-9+/]*={0,2}"}.items():
        found=re.findall(r"^"+prefix+"HELPER_RECEIPT_"+name+"=("+pattern+r")\r?$",text,re.M)
        require(len(found)==1,"Expected one actual receipt "+name+" line")
        fields[name]=found[0]
    exits=re.findall(r"^"+prefix+r"HELPER_FINALIZER_EXIT=(-?[0-9]+)\r?$",text,re.M)
    require(len(exits)==1,"Expected one actual finalizer exit")
    size=int(fields["BYTES"])
    require(0<size<=512*1024,"Receipt exceeds emission bound")
    require(len(fields["BASE64"])==4*((size+2)//3),"Base64 length differs")
    raw=base64.b64decode(fields["BASE64"],validate=True)
    require(len(raw)==size and sha(raw)==fields["SHA256"],"Receipt bytes or hash differ")
    value=json_load(raw)
    require(isinstance(value,dict),"Receipt must be an object")
    return raw,value,int(exits[0])

def audit_source(modules):
    return ("".join("import "+m["name"]+"\n" for m in modules)+"\n"+
        "".join("#check "+n+"\n#print axioms "+n+"\n" for m in modules for n in m["declarations"])).encode()

def parse_messages(raw):
    messages=[]
    for i,line in enumerate(raw.decode("utf-8").splitlines(),1):
        if not line.strip(): continue
        try: value=json_load(line)
        except (ValueError,TypeError) as exc: raise ValueError("Compiler JSON line %d: %s"%(i,exc))
        require(isinstance(value,dict),"Compiler JSON entry is not an object")
        messages.append(value)
    return messages

def axiom_reports(raw):
    reports={};duplicates=[]
    pattern=re.compile(r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$")
    messages=parse_messages(raw)
    for message in messages:
        match=pattern.fullmatch(str(message.get("data","")).strip())
        if not match: continue
        name=match.group(1)
        if name in reports:duplicates.append(name)
        reports[name]=[] if match.group(2) is None else [
            x.strip() for x in match.group(2).split(",") if x.strip()]
    return reports,duplicates,[m for m in messages if m.get("severity")=="error"]

def metadata(run,job,expected,profile,commit):
    require(re.fullmatch(r"[a-f0-9]{40}",commit) is not None,"Invalid expected commit")
    require(run["head_sha"]==job["head_sha"]==commit,"Wrong run/job commit")
    require(run["id"]==expected["run_id"] and job["id"]==expected["job_id"],"Wrong run/job ID")
    require(job["run_id"]==run["id"],"Job belongs to another run")
    require(run["repository"]["full_name"]==expected["repository"]==REPOSITORY,"Wrong repository")
    require(run["head_branch"]==job["head_branch"]==expected["branch"]==BRANCH,"Wrong branch")
    require(run["path"]==expected["workflow_path"]==profile["workflow_path"],"Wrong workflow path")
    require(run["name"]==job["workflow_name"]==expected["workflow_name"]==profile["workflow_name"],
            "Wrong workflow name")
    require(job["name"]==expected["job_name"]=="helpers","Wrong job name")
    require(run["run_attempt"]==job["run_attempt"]==expected["run_attempt"],"Wrong attempt")
    require(run["event"]=="push" and run["status"]==job["status"]=="completed","Run not completed push")
    require(expected.get("audit_module",AUDIT)==AUDIT,"Unexpected audit module")

def frozen_packet(packet,manifest_bytes,request_bytes):
    digest=sha(request_bytes)
    require(digest in PROFILES,"Unsupported request bytes; independently review a new profile first")
    profile={**PROFILES[digest],"request_sha256":digest}
    require(sha(manifest_bytes)==profile["manifest_sha256"],"Frozen packet manifest changed")
    manifest=json_load(manifest_bytes);request=json_load(request_bytes)
    require(manifest["repository"]==REPOSITORY and manifest["intended_branch"]==BRANCH,
            "Frozen manifest route changed")
    prefix=manifest["packet"]+"/"
    files={f["path"][len(prefix):]:f for f in manifest["files"] if f["path"].startswith(prefix)}
    require(len(files)==len([f for f in manifest["files"] if f["path"].startswith(prefix)]),
            "Duplicate packet path")
    for name,identity in files.items():
        path=packet/name
        require(path.is_file() and not path.is_symlink(),"Missing static packet source: "+name)
        raw=path.read_bytes()
        require(len(raw)==identity["bytes"] and sha(raw)==identity["sha256"],
                "Static packet source differs: "+name)
    require((packet/"helper-request.json").read_bytes()==request_bytes,"Request path differs")
    require(len(request["modules"])==profile["modules"],"Module scope changed")
    names=[n for m in request["modules"] for n in m["declarations"]]
    require(len(names)==len(set(names))==request["total_theorem_count"]==profile["reports"],
            "Declaration scope changed")
    require(request["research_helpers_only"] is True and all(request[k] is False for k in
        ("official_checked","full_root_accepted","publication_ready","full_catalog_refutation_kernel_checked")),
        "Request acceptance scope changed")
    require(request["resource_policy"]["memory"]=="6g" and request["resource_policy"]["cpus"]==2,
            "Resource policy changed")
    return request,profile,files

def inherited_references(packet,request):
    reuse=request["reuse"]
    raw=(packet/"reference/passed-probe-receipt.json").read_bytes()
    integrity_raw=(packet/"reference/passed-probe-artifact-integrity.json").read_bytes()
    require(len(raw)==reuse["receipt_bytes"] and sha(raw)==reuse["receipt_sha256"],"Prior receipt changed")
    require(sha(integrity_raw)==reuse["reference_integrity_sha256"],"Prior object manifest changed")
    prior=json_load(raw);integrity=json_load(integrity_raw)
    require(all(prior[k] is True for k in
        ("helper_check_passed","kernel_compile_success","axioms_allowed","pinned_inputs_verified")),
        "Prior evidence not accepted")
    require(prior["pins"]==request["pins"] and prior["evidence_commit"]==reuse["evidence_commit"],
            "Prior pins or commit changed")
    require(integrity["integrity_passed"] is True and integrity["hosted_helper_check_passed"] is True,
            "Prior artifact was not accepted")
    require(integrity["run_id"]==reuse["run_id"] and integrity["artifact_id"]==reuse["artifact_id"]
        and integrity["zip_bytes"]==reuse["zip_bytes"] and integrity["zip_sha256"]==reuse["zip_sha256"],
        "Prior artifact identity changed")
    require(integrity["raw_receipt_sha256"]==sha(raw) and integrity["raw_receipt_bytes"]==len(raw),
            "Prior artifact receipt differs")
    table={f["path"]:f for f in integrity["files"]}
    require(len(table)==len(integrity["files"])==75,"Prior artifact member inventory changed")
    ledger=prior["compile_ledger"];rows={r["module"]:r for r in ledger["modules"]}
    require(list(rows)==reuse["module_names"] and ledger["all_modules_compiled"] is True,
            "Prior module inventory or status changed")
    inherited={m["name"]:m for m in request["modules"] if m["execution_kind"]=="reused_verified"}
    require(list(inherited)==reuse["module_names"] and len(inherited)==8,"Expected eight inherited modules")
    names=[n for m in inherited.values() for n in m["declarations"]]
    require(len(names)==12 and set(prior["axioms"])==set(names)
        and not prior["missing_axiom_reports"] and not prior["duplicate_axiom_reports"]
        and all(set(a)<=ALLOWED for a in prior["axioms"].values()),"Prior reports changed")
    for name,m in inherited.items():
        row=rows[name]
        require(row["kernel_compile_success"] is True and row["exit_code"]==0
            and row["source_sha256"]==m["sha256"]==table["source/"+name+".lean"]["sha256"]
            and row["olean_sha256"]==reuse["olean_sha256"][name]==table["build/"+name+".olean"]["sha256"],
            "Prior source/object mismatch: "+name)
    return prior,table,rows

def audit_row_success(row,expected_source):
    return (row.get("kernel_compile_success") is True and row.get("exit_code")==0
        and row.get("stopped_for") is None and row.get("source_sha256")==expected_source
        and row.get("fresh_kernel_compilation_performed") is True
        and row.get("scheduler_action")=="compile" and row.get("compiler_errors")==[]
        and row.get("json_parse_error_lines")==[]
        and re.fullmatch(r"[a-f0-9]{64}",str(row.get("olean_sha256",""))) is not None)

def row_success(row,module,prior_row,reuse):
    if module["execution_kind"]=="fresh_compile":return audit_row_success(row,module["sha256"])
    return (row.get("kernel_compile_success") is True and row.get("exit_code") is None
        and row.get("command")==[] and row.get("elapsed_seconds")==row.get("timeout_seconds")==0
        and row.get("stopped_for") is None and row.get("scheduler_action")=="reused_verified"
        and row.get("fresh_kernel_compilation_performed") is False
        and row.get("source_sha256")==module["sha256"]==prior_row["source_sha256"]
        and row.get("olean_sha256")==prior_row["olean_sha256"]==reuse["olean_sha256"][module["name"]]
        and row.get("stdout_sha256")==prior_row["stdout_sha256"]
        and row.get("stderr_sha256")==prior_row["stderr_sha256"]
        and row.get("prior_exit_code")==0 and row.get("prior_elapsed_seconds")==prior_row["elapsed_seconds"]
        and row.get("prior_run_id")==reuse["run_id"] and row.get("prior_job_id")==reuse["job_id"]
        and row.get("prior_artifact_id")==reuse["artifact_id"]
        and row.get("prior_receipt_sha256")==reuse["receipt_sha256"]
        and row.get("local_imports")==module["local_imports"]
        and row.get("compiler_errors")==[] and row.get("json_parse_error_lines")==[])

def assess_receipt(receipt,request,profile,run,job,commit,finalizer,prior_rows):
    modules=request["modules"];names=[n for m in modules for n in m["declarations"]]
    rows=receipt.get("compile_ledger",{}).get("modules",[])
    ledger=receipt.get("compile_ledger",{});audit=ledger.get("audit",{})
    source={m["name"]:m["sha256"] for m in modules};by_name={m["name"]:m for m in modules}
    reports=receipt.get("axioms",{})
    ordered=isinstance(rows,list) and [r.get("module") for r in rows]==list(source)
    gates={
      "request_and_source_identity":receipt.get("request_sha256")==profile["request_sha256"] and receipt.get("pins")==request["pins"]
          and receipt.get("source_sha256")==source and receipt.get("evidence_commit")==commit,
      "receipt_exact_scope":receipt.get("packet_kind")==request["packet_kind"]
          and receipt.get("packet_revision")==request["packet_revision"]
          and receipt.get("module_count")==profile["modules"] and receipt.get("theorem_count")==profile["reports"]
          and receipt.get("new_theorem_count")==request["new_theorem_count"]
          and receipt.get("dependency_theorem_count")==12 and receipt.get("inherited_module_count")==8
          and receipt.get("fresh_module_count")==profile["fresh"]
          and receipt.get("inherited_modules_are_fresh_compilations") is False,
      "research_scope_and_no_official_claim":receipt.get("research_helpers_only") is True and all(
          receipt.get(k) is False for k in ("official_checked","official_tools_check_sh_run",
                                          "full_root_accepted","publication_ready")),
      "actual_run_and_job_succeeded":run["conclusion"]==job["conclusion"]=="success",
      "actual_finalizer_and_helper_zero":finalizer==receipt.get("exit_code")==0,
      "self_reported_gates_passed":all(receipt.get(k) is True for k in
          ("helper_check_passed","kernel_compile_success","pinned_inputs_verified","axioms_allowed")),
      "all_exact_module_origins_passed":ordered and all(
          row_success(r,by_name[r["module"]],prior_rows.get(r["module"]),request["reuse"]) for r in rows),
      "complete_fresh_audit":ledger.get("all_required_modules_verified") is True
          and ledger.get("audit_scope")=="all_modules"
          and ledger.get("audit_module_names")==list(source) and ledger.get("audit_theorem_names")==names
          and audit.get("module")==AUDIT and audit_row_success(audit,sha(audit_source(modules))),
      "complete_allowed_reports":isinstance(reports,dict) and set(reports)==set(names)
          and all(isinstance(a,list) and set(a)<=ALLOWED for a in reports.values())
          and receipt.get("observed_axiom_report_count")==len(names)
          and all(receipt.get(k)==[] for k in
              ("missing_axiom_reports","duplicate_axiom_reports","audit_json_parse_error_lines")),
      "runtime_and_reuse_validated":ledger.get("runtime_pins_verified") is True
          and ledger.get("source_hashes_verified") is True
          and ledger.get("inherited_validation",{}).get("status")=="reused_verified"
          and receipt.get("reuse_specification")==request["reuse"]
          and ledger.get("reuse_origin")==request["reuse"],
      "measured_pilot_gate_passed":ledger.get("pilot_plan",{}).get("accepted") is True,
    }
    if profile["scope"]=="bounded_pilots":
        gates["bounded_scope_preserved"]=(receipt.get("bounded_pilots_kernel_checked") is True
          and receipt.get("concrete_catalog_refutation_kernel_checked") is False
          and receipt.get("full_scan_enabled") is False and receipt.get("full_catalog_statement") is None
          and receipt.get("checked_positive_additions") is None and receipt.get("checked_chunk_count") is None
          and receipt.get("checked_pilot_distinct_steps")==profile["distinct_steps"])
    else:
        gates["full_refutation_scope_exact"]=(receipt.get("concrete_catalog_refutation_kernel_checked") is True
          and receipt.get("checked_positive_additions")==19836 and receipt.get("checked_chunk_count")==78
          and receipt.get("full_catalog_statement")==
            "Packing35.CatalogRupCore.Impossible Packing35.CatalogRupReview.catalogDB 56519")
    return gates

def event_counts(text):
    if text is None:return {}
    result={}
    for line in text.splitlines():
        parts=line.split()
        require(len(parts)==2 and parts[0] not in result and parts[1].isdigit(),"Malformed cgroup counter")
        result[parts[0]]=int(parts[1])
    return result

def utc_epoch(text):
    value=datetime.fromisoformat(text)
    require(value.utcoffset() is not None and value.utcoffset().total_seconds()==0,"Timestamp not UTC")
    return value.timestamp()

def resource_gates(receipt,request,profile):
    ledger=receipt["compile_ledger"];policy=request["resource_policy"]
    rows=ledger["modules"];fresh=[r for r in rows if r.get("scheduler_action")=="compile"]
    audit=ledger["audit"]
    fresh_with_audit=fresh+[audit]
    budget=ledger["absolute_compile_budget_seconds"]
    gates={"compiler_budget_bounded":0<budget<=policy["global_seconds"]
        and ledger["configured_max_compile_budget_seconds"]==policy["global_seconds"],
        "audit_reserve_exact":ledger["audit_reserve_seconds"]==policy["audit_reserve_seconds"],
        "no_successful_compile_has_new_oom":True,"fresh_deadlines_bounded":True}
    for r in fresh_with_audit:
        if r.get("scheduler_action")!="compile":continue
        before,after=event_counts(r.get("cgroup_memory_events_before")),event_counts(r.get("cgroup_memory_events_after"))
        if r.get("kernel_compile_success") is True:
            gates["no_successful_compile_has_new_oom"] &= bool(before and after and
                all(after.get(k,0)==before.get(k,0) for k in ("oom","oom_kill","oom_group_kill")))
        cap=r["configured_cap_seconds"];timeout=r["timeout_seconds"];elapsed=r["elapsed_seconds"]
        gates["fresh_deadlines_bounded"] &= (0<timeout<=cap and 0<=elapsed<=timeout+2.5
            and abs(utc_epoch(r["deadline_utc"])-utc_epoch(r["started_utc"])-timeout)<1)
    gates["audit_cap_exact"]=audit.get("configured_cap_seconds")==policy["audit_reserve_seconds"]
    gates["audit_starts_after_module_compilers"]=audit.get("scheduler_action")=="compile" and all(
        utc_epoch(audit["started_utc"])+0.05>=utc_epoch(r["started_utc"])+r["elapsed_seconds"] for r in fresh)
    plan=ledger["pilot_plan"];by={r["module"]:r for r in rows}
    if profile["scope"]=="bounded_pilots":
        selected=[by[p["module"]] for p in request["pilot_modules"]]
        measured=all(r.get("kernel_compile_success") is True and isinstance(r.get("peak_rss_kib"),int)
            and r["peak_rss_kib"]<=policy["process_rss_abort_kib"] for r in selected)
        gates["both_pilot_measurements_within_guard"]=measured
        gates["pilot_deadline_caps_exact"]=all(r.get("configured_cap_seconds")==policy["module_seconds"][r["module"]]
            and r.get("process_rss_abort_kib")==policy["process_rss_abort_kib"] for r in selected)
        if all(r.get("started_utc") for r in selected):
            gates["sequential_pilots"]=utc_epoch(selected[1]["started_utc"])+0.01>=(
                utc_epoch(selected[0]["started_utc"])+selected[0]["elapsed_seconds"])
        else:gates["sequential_pilots"]=False
        workers=(2 if all(r["peak_rss_kib"]<=policy["possible_two_worker_rss_kib"] for r in selected) else 1) if measured else None
        gates["pilot_resource_summary_exact"]=plan.get("accepted") is measured and plan.get("full_scan_enabled") is False \
            and plan.get("possible_worker_count_from_rss")==workers \
            and plan.get("kernel_result_inferred_from_timing") is False \
            and plan.get("extrapolation_is_not_a_resource_guarantee") is True
        gates["no_full_groups_scheduled"]=ledger.get("parallel_proof_groups")==0 and ledger.get("parallel_pilot_compiles")==1
        gates["pilot_observations_exact"]=plan.get("observations")==[{k:r.get(k) for k in
            ("module","elapsed_seconds","peak_rss_kib","kernel_compile_success","stopped_for")} for r in selected]
        gates["pilot_distinct_step_count_exact"]=plan.get("distinct_measured_steps")==(profile["distinct_steps"] if measured else None)
    else:
        pilot=by["CatalogPilot35"]
        measured=pilot.get("kernel_compile_success") is True and isinstance(pilot.get("peak_rss_kib"),int) \
            and pilot["peak_rss_kib"]<=policy["pilot_peak_rss_limit_kib"]
        gates["full_pilot_measurement_within_limit"]=measured
        gates["full_pilot_cap_exact"]=pilot.get("configured_cap_seconds")==policy["pilot_seconds"]
        caps={g["module"]:max(policy["minimum_group_seconds"],math.ceil(policy["group_startup_margin_seconds"]+
            policy["calibration_factor"]*pilot["elapsed_seconds"]*g["hints"]/35674)) for g in request["proof_groups"]}
        gates["full_calibration_caps_reproduced"]=measured and all(c<=policy["maximum_group_seconds"] for c in caps.values()) \
            and plan.get("actual_group_caps_seconds")==caps \
            and plan.get("conservative_parallel_cap_bound_seconds")==(sum(caps.values())+max(caps.values()))/2 \
            and plan.get("available_group_seconds",0)>=(sum(caps.values())+max(caps.values()))/2
        events=[]
        for name in caps:
            r=by[name]
            if r.get("scheduler_action")=="compile":
                events.extend([(utc_epoch(r["started_utc"]),1),
                    (utc_epoch(r["started_utc"])+r["elapsed_seconds"],-1)])
        active=maximum=0
        for _,delta in sorted(events,key=lambda x:(x[0],x[1])):
            active+=delta;maximum=max(maximum,active)
        gates["at_most_two_group_compilers"]=maximum<=2 and ledger.get("parallel_proof_groups")==2
        gates["fresh_group_caps_exact"]=all(by[n].get("configured_cap_seconds")==caps[n] for n in caps)
        root=by["CatalogRefutation35"]
        gates["root_cap_exact"]=root.get("configured_cap_seconds")==policy["assembly_reserve_seconds"]
        gates["all_groups_before_root"]=len(events)==2*len(caps) and root.get("scheduler_action")=="compile" and all(
            utc_epoch(root["started_utc"])+0.01>=utc_epoch(by[n]["started_utc"])+by[n]["elapsed_seconds"] for n in caps)
    return gates

def verify_artifact_bytes(raw_zip,artifact_metadata,receipt_bytes,receipt,request,profile,
                          run,job,packet,static_files,prior,prior_table,prior_rows):
    artifacts=artifact_metadata["artifacts"]
    require(len(artifacts)==1,"Expected one exact workflow artifact")
    artifact=artifacts[0]
    require(0<len(raw_zip)<=256_000_000 and len(raw_zip)==artifact["size_in_bytes"],
            "Artifact archive size differs or exceeds bound")
    require(artifact["digest"]=="sha256:"+sha(raw_zip),"Artifact digest differs")
    expected_name=Path(profile["workflow_path"]).stem+"-"+run["head_sha"]+"-"+str(run["run_attempt"])
    require(artifact["name"]==expected_name,"Artifact name differs")
    origin=artifact["workflow_run"]
    require(origin["id"]==run["id"] and origin["head_sha"]==run["head_sha"]==receipt["evidence_commit"]
        and origin["head_branch"]==run["head_branch"],"Artifact belongs to another run")
    require(artifact.get("expired") is False,"Artifact is expired")
    members=[];checks={};prior_evidence=[]
    with zipfile.ZipFile(io.BytesIO(raw_zip)) as z:
        infos=z.infolist()
        require(len(infos)<=200 and sum(i.file_size for i in infos)<=512_000_000,
                "Artifact member or expanded-size limit exceeded")
        seen=set()
        for info in infos:
            p=PurePosixPath(info.filename)
            require(bool(info.filename) and not p.is_absolute() and ".." not in p.parts
                and "\\" not in info.filename and not info.is_dir() and info.filename not in seen
                and not stat.S_ISLNK(info.external_attr>>16),"Unsafe or duplicate artifact member")
            require(info.compress_type in (zipfile.ZIP_STORED,zipfile.ZIP_DEFLATED),"Unexpected ZIP codec")
            seen.add(info.filename);h=hashlib.sha256();size=0
            with z.open(info) as stream:
                for block in iter(lambda:stream.read(1048576),b""):size+=len(block);h.update(block)
            require(size==info.file_size,"Artifact member length differs")
            members.append({"path":info.filename,"bytes":size,"sha256":h.hexdigest()})
        table={m["path"]:m for m in members}
        def small(name):
            require(name in table and table[name]["bytes"]<=2_000_000,"Missing or oversized small evidence: "+name)
            return z.read(name)
        def obj(name):return json_load(small(name))
        def member_hash(name,digest,length=None):
            require(name in table and table[name]["sha256"]==digest
                and (length is None or table[name]["bytes"]==length),"Artifact member identity differs: "+name)
        require(small("research-helper-receipt.json")==receipt_bytes and
            small("final-receipt.stdout.log")==receipt_bytes,"Console receipt differs from artifact")
        before_name="research-helper-receipt.before-finalizer.json"
        before_present=before_name in table
        changed=[]
        if before_present:
            before=obj(before_name)
            changed=sorted(k for k in set(before)|set(receipt) if before.get(k)!=receipt.get(k))
            require(set(changed)<={"created_utc"},"Finalizer changed receipt semantics")
        # Missing pre-finalizer output is retained as a diagnostic fact. The final
        # exact receipt still requires all acceptance evidence below.
        for name in ("helper-request.json","source-provenance.json","run_hosted.py","run_hosted.sh",
                     "build_certificate.py",profile["driver"],profile["generator"],"fetch_previous.py"):
            identity=static_files[name]
            member_hash(name,identity["sha256"],identity["bytes"])
            require(small(name)==(packet/name).read_bytes(),"Copied source bytes differ: "+name)
        require(obj("generated-manifest.json")==request["generation"]["manifest"],
                "Generated trace/source manifest differs")
        generation=request["generation"]
        member_hash("catalog-certificate-source.tar.gz",generation["archive_sha256"],generation["archive_bytes"])
        for m in request["modules"]:member_hash("source/"+m["name"]+".lean",m["sha256"],m["bytes"])
        member_hash("pinned-statement.lean",request["pins"]["statement_sha256"])
        member_hash("lake-manifest.json",request["pins"]["manifest_sha256"])
        manifest=obj("lake-manifest.json")
        heads={p["name"]:p["rev"] for p in manifest["packages"]}
        require(len(heads)==len(manifest["packages"])==9,"Dependency inventory changed")
        observed={}
        for line in small("dependency-heads.tsv").decode().splitlines():
            pair=line.split("\t")
            require(len(pair)==2 and pair[0] not in observed,"Malformed dependency HEAD record")
            observed[pair[0]]=pair[1]
        ledger=obj("compile-ledger.json")
        require(ledger==receipt["compile_ledger"],"Compile ledger differs from receipt")
        require(observed==heads==ledger["dependency_heads"] and heads["mathlib"]==request["pins"]["mathlib_commit"],
                "Dependency HEADs differ")
        version="Lean (version 4.33.1, x86_64-unknown-linux-gnu, commit "+request["pins"]["lean_commit"]+", Release)"
        require(small("lean-version.txt").decode().strip()==ledger["lean_version"]==version,
                "Lean release/version differs")
        archive_hash=small("lean-archive.sha256").decode().split()
        require(len(archive_hash)==2 and archive_hash[0]==request["pins"]["lean_archive_sha256"],
                "Lean archive checksum differs")
        require(int(small("actual-compiler-budget-seconds.txt").decode().strip())==
            ledger["absolute_compile_budget_seconds"],"Compiler budget differs")
        validation=obj("source-validation.json");post=obj("post-validation.json")
        for filename,key in (("run_hosted.py","driver_sha256"),("run_hosted.sh","shell_sha256"),
                             (profile["driver"],profile["driver_key"]),
                             (profile["generator"],profile["generator_key"]),("fetch_previous.py","fetcher_sha256")):
            require(validation[key]==static_files[filename]["sha256"],"Runner source binding differs: "+key)
        require(validation["request_sha256"]==profile["request_sha256"] and validation["pins"]==request["pins"]
            and validation["evidence_commit"]==run["head_sha"],"Source validation identity differs")
        require(validation["source_pins_passed"] is True and validation["helper_source_policy_passed"] is True
            and validation["module_count"]==profile["modules"] and validation["theorem_count"]==profile["reports"]
            and validation["packet_kind"]==request["packet_kind"] and validation["packet_revision"]==request["packet_revision"],
            "Source-validation contract differs")
        require(validation["official_checker_sources_modified"] is False and validation["official_checker_run"] is False
            and validation["canonical_statement_unmodified"] is True
            and validation["statement_imported_by_probe_modules"] is False,
            "Source-validation scope differs")
        require(post["all_inputs_unchanged"] is True and post["inherited_objects_unchanged"] is True
            and post[profile["post_key"]] is True and post["official_checker_run"] is False
            and post["official_checker_sources_modified"] is False and post["official_checked"] is False,
            "Post-validation failed")
        member_hash("formal-original-lakefile.toml",validation["formal_lakefile_before_sha256"])
        staging=b'\n[[lean_lib]]\nname = "OMAStatements"\nglobs = ["OMAStatements.+"]\nleanOptions = { autoImplicit = true, relaxedAutoImplicit = true }\n'
        require(sha(small("formal-original-lakefile.toml")+staging)==validation["formal_lakefile_staged_sha256"],
                "Staged lakefile binding differs")
        copied=("research-helper-receipt.json","compile-ledger.json","source-validation.json",
                "post-validation.json","helper-request.json","run_hosted.py","run_hosted.sh",
                "dependency-heads.tsv","lean-version.txt",AUDIT+".lean",AUDIT+".jsonl",AUDIT+".stderr.log")
        expected_copied={"inherited-evidence/"+n for n in copied}|{"inherited-evidence/artifact-integrity.json"}
        require({n for n in table if n.startswith("inherited-evidence/")}==expected_copied,
                "Inherited evidence inventory differs")
        for name in copied:
            identity=prior_table[name]
            member_hash("inherited-evidence/"+name,identity["sha256"],identity["bytes"]);prior_evidence.append(name)
        member_hash("inherited-evidence/artifact-integrity.json",request["reuse"]["reference_integrity_sha256"])
        require(obj("inherited-evidence/research-helper-receipt.json")==prior,"Copied prior receipt differs")
        old_validation=obj("inherited-evidence/source-validation.json")
        require(post["canonical_bindings_after"]==validation["canonical_bindings_before"]==
                old_validation["canonical_bindings_before"],"Canonical source bindings differ")
        old_reports,old_duplicates,old_errors=axiom_reports(small("inherited-evidence/"+AUDIT+".jsonl"))
        require(old_reports==prior["axioms"] and not old_duplicates and not old_errors,
                "Independent inherited audit readback differs")
        reuse=request["reuse"]
        expected_reuse={"status":"reused_verified","run_id":reuse["run_id"],"job_id":reuse["job_id"],
            "artifact_id":reuse["artifact_id"],"evidence_commit":reuse["evidence_commit"],
            "receipt_sha256":reuse["receipt_sha256"],"zip_sha256":reuse["zip_sha256"],
            "verified_file_count":75,"module_names":reuse["module_names"],
            "fresh_kernel_compilation_performed":False,"official_checked":False}
        require(obj("reuse-validation.json")==ledger["inherited_validation"]==expected_reuse,
                "Inherited validation binding differs")
        downloaded=obj("reuse-download.json")
        for key,value in {"status":"reused_verified","artifact_id":reuse["artifact_id"],"run_id":reuse["run_id"],
            "evidence_commit":reuse["evidence_commit"],"zip_bytes":reuse["zip_bytes"],"zip_sha256":reuse["zip_sha256"],
            "reference_sha256":reuse["reference_integrity_sha256"],"verified_file_count":75,
            "all_member_bytes_verified":True,"temporary_storage_credentials_forwarded":False,
            "fresh_kernel_compilation_performed":False,"official_checked":False}.items():
            require(downloaded.get(key)==value,"Inherited download binding differs: "+key)
        modules={m["name"]:m for m in request["modules"]}
        rows=ledger["modules"]
        require([r["module"] for r in rows]==list(modules),"Current module inventory differs")
        audit=ledger["audit"];require(audit["module"]==AUDIT,"Wrong audit record")
        passed,reused,failed,skipped=[],[],[],[]
        expected_build=set()
        for row in rows+[audit]:
            name=row["module"]
            source=name+".lean" if name==AUDIT else "source/"+name+".lean"
            member_hash(source,row["source_sha256"])
            member_hash(name+".jsonl",row["stdout_sha256"])
            member_hash(name+".stderr.log",row["stderr_sha256"])
            binary="build/"+name+".olean"
            if row.get("kernel_compile_success") is True:
                member_hash(binary,row["olean_sha256"]);expected_build.add(binary)
                if name in reuse["module_names"]:
                    require(row_success(row,modules[name],prior_rows[name],reuse),"Inherited execution label differs: "+name)
                    for path in (source,name+".jsonl",name+".stderr.log",binary):
                        identity=prior_table[path];member_hash(path,identity["sha256"],identity["bytes"])
                    reused.append(name)
                else:
                    require(audit_row_success(row,row["source_sha256"]),"Fresh compile record invalid: "+name)
                    passed.append(name)
            else:
                require(binary not in table and "olean_sha256" not in row,"Failed module has accepted object")
                (skipped if row.get("scheduler_action")=="skip" else failed).append(name)
                if "unaccepted_object_sha256" in row:
                    member_hash(name+".unaccepted.olean",row["unaccepted_object_sha256"])
            if row.get("scheduler_action")=="compile":
                lean="/home/runner/work/_temp/c3333-independent-lean-%s-%s/lean-4.33.1-linux/bin/lean"%(run["id"],run["run_attempt"])
                source_path="/out/"+AUDIT+".lean" if name==AUDIT else "/packet/derived/"+name+".lean"
                expected_cmd=[lean,"-j1","--json","-DautoImplicit=false","-DmaxHeartbeats=1000000",
                    "-DmaxRecDepth=4096","-o","/out/build/"+name+".olean",source_path]
                require(row["command"]==expected_cmd,"Fresh compiler command differs: "+name)
                messages=parse_messages(small(name+".jsonl"))
                actual_errors=[m for m in messages if m.get("severity")=="error"]
                require(actual_errors==row["compiler_errors"] and row["json_parse_error_lines"]==[],
                        "Compiler diagnostic record differs")
        require({n for n in table if n.startswith("build/")}==expected_build,"Unexpected accepted object inventory")
        successful=[m for m in request["modules"] if m["name"] in passed+reused]
        expected_scope="all_modules" if len(successful)==len(modules) else "successful_modules_only"
        require(ledger["audit_scope"]==expected_scope and ledger["audit_module_names"]==[m["name"] for m in successful],
                "Audit module scope differs")
        expected_names=[n for m in successful for n in m["declarations"]]
        require(ledger["audit_theorem_names"]==expected_names,"Audit declaration scope differs")
        expected_audit=audit_source(successful)
        require(small(AUDIT+".lean")==expected_audit and ledger["audit_source_sha256"]==sha(expected_audit),
                "Independent audit source differs")
        reports,duplicates,errors=axiom_reports(small(AUDIT+".jsonl"))
        require(reports==receipt["axioms"] and duplicates==receipt["duplicate_axiom_reports"],
                "Raw audit reports differ from receipt")
        require(receipt["observed_axiom_report_count"]==len(reports)
            and receipt["missing_axiom_reports"]==sorted(set(n for m in modules.values() for n in m["declarations"])-set(reports)),
            "Audit report coverage differs")
        checks["all_expected_raw_reports_present"]=set(reports)==set(n for m in modules.values() for n in m["declarations"])
        checks["raw_axioms_allowed"]=not duplicates and not errors and all(set(a)<=ALLOWED for a in reports.values())
        checks["raw_audit_compile_passed"]=audit_row_success(audit,sha(expected_audit))
        require(obj("pilot-plan.json")==ledger["pilot_plan"],"Pilot plan differs")
        checks.update(resource_gates(receipt,request,profile))
        helper_exit=int(small("helper.exit").decode().strip())
        execution_exit=int(small("execution.exit").decode().strip())
        require(helper_exit==receipt["exit_code"],"Helper exit file differs")
        checks["shell_and_helper_exit_zero"]=helper_exit==execution_exit==0
    result={"kind":"independent_mixed_reuse_rup_artifact_review","integrity_passed":True,
        "run_id":run["id"],"job_id":job["id"],"commit":run["head_sha"],"artifact_id":artifact["id"],
        "zip_bytes":len(raw_zip),"zip_sha256":sha(raw_zip),"raw_receipt_bytes":len(receipt_bytes),
        "raw_receipt_sha256":sha(receipt_bytes),"pre_finalizer_snapshot_present":before_present,
        "pre_finalizer_difference_fields":changed,"reused_verified_modules":reused,
        "fresh_compiled_modules_including_audit":passed,"failed_modules":failed,"skipped_modules":skipped,
        "independently_parsed_axiom_reports":len(reports),"inherited_raw_audit_reports":len(old_reports),
        "inherited_evidence_files_verified":prior_evidence,"acceptance_gates":checks,
        "all_acceptance_gates_passed":all(checks.values()),"files":members,
        "fresh_checker_executed_by_reader":False,"official_checked":False,"full_root_accepted":False,
        "publication_ready":False}
    return result

def main():
    p=argparse.ArgumentParser(description=__doc__)
    for name in ("logs","packet","packet-manifest","run","job","identity","commit","output"):
        p.add_argument("--"+name,required=True)
    p.add_argument("--artifacts",help="Exact GitHub artifacts metadata JSON")
    p.add_argument("--zip",dest="zip_path",help="ZIP path, or - for bounded binary stdin")
    a=p.parse_args()
    output=Path(a.output);require(not output.is_symlink(),"Output-directory symlink prohibited")
    output.mkdir(parents=True,exist_ok=True)
    logs=Path(a.logs).read_bytes()
    raw,receipt,finalizer=recover(logs)
    # Save the real raw receipt before any metadata, schema, or artifact checks.
    save_exact(output/"research-helper-receipt.json",raw)
    result={"kind":"independent_mixed_reuse_rup_readback","passed":False,
        "receipt_readback_passed":False,"artifact_integrity_checked":False,
        "raw_receipt_bytes":len(raw),"raw_receipt_sha256":sha(raw),"logs_sha256":sha(logs),
        "finalizer_exit":finalizer,"commit":a.commit,"official_checked":False,
        "full_root_accepted":False,"publication_ready":False,"fresh_checker_executed_by_reader":False,
        "reader_source_sha256":sha(Path(__file__).read_bytes())}
    try:
        packet=Path(a.packet)
        request_bytes=(packet/"helper-request.json").read_bytes()
        manifest_bytes=Path(a.packet_manifest).read_bytes()
        request,profile,files=frozen_packet(packet,manifest_bytes,request_bytes)
        run=json_load(Path(a.run).read_bytes());job=json_load(Path(a.job).read_bytes())
        expected=json_load(Path(a.identity).read_bytes())
        metadata(run,job,expected,profile,a.commit)
        prior,prior_table,prior_rows=inherited_references(packet,request)
        gates=assess_receipt(receipt,request,profile,run,job,a.commit,finalizer,prior_rows)
        result.update(run_id=run["id"],job_id=job["id"],run_url=run["html_url"],job_url=job["html_url"],
            request_sha256=sha(request_bytes),packet_manifest_sha256=sha(manifest_bytes),
            scope=profile["scope"],receipt_gates=gates,receipt_readback_passed=all(gates.values()),
            failed_receipt_gates=[k for k,v in gates.items() if not v])
        require(bool(a.artifacts)==bool(a.zip_path),"Supply artifact metadata and ZIP together")
        if a.artifacts:
            artifact_metadata=json_load(Path(a.artifacts).read_bytes())
            if a.zip_path=="-":zip_bytes=sys.stdin.buffer.read(256_000_001)
            else:
                path=Path(a.zip_path)
                require(path.stat().st_size<=256_000_000,"ZIP exceeds compressed-byte limit")
                zip_bytes=path.read_bytes()
            artifact=verify_artifact_bytes(zip_bytes,artifact_metadata,raw,receipt,request,profile,
                run,job,packet,files,prior,prior_table,prior_rows)
            save_exact(output/"artifact-integrity.json",(json.dumps(artifact,indent=2)+"\n").encode())
            result.update(artifact_integrity_checked=True,artifact_integrity_passed=artifact["integrity_passed"],
                artifact_acceptance_gates=artifact["acceptance_gates"],
                artifact_acceptance_gates_passed=artifact["all_acceptance_gates_passed"],
                artifact_id=artifact["artifact_id"],zip_sha256=artifact["zip_sha256"],
                failed_artifact_gates=[k for k,v in artifact["acceptance_gates"].items() if not v])
            result["passed"]=bool(all(gates.values()) and artifact["integrity_passed"]
                and artifact["all_acceptance_gates_passed"])
        else:
            result["artifact_not_supplied"]=True
            result["acceptance_requires_artifact"]=True
    except (ValueError,TypeError,KeyError,AttributeError,OSError,zipfile.BadZipFile) as exc:
        result["validation_error"]=str(exc)
        result["passed"]=False
    result["bounded_pilots_independently_verified"]=bool(result["passed"] and result.get("scope")=="bounded_pilots")
    result["concrete_catalog_refutation_independently_verified"]=bool(result["passed"] and result.get("scope")=="full_refutation")
    save_exact(output/"receipt-readback.json",(json.dumps(result,indent=2)+"\n").encode())
    print(json.dumps(result,indent=2))
    return 0 if result["passed"] else 1

if __name__=="__main__":raise SystemExit(main())
