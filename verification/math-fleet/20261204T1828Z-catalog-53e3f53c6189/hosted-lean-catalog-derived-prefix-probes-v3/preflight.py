#!/usr/bin/env python3
"""Execute preparation gates and synthetic charged-memory checks, never Lean."""
from __future__ import annotations
import argparse, ast, hashlib, importlib.util, inspect, json, os, re, shutil, subprocess, sys, tempfile, time
from datetime import datetime, timezone
from pathlib import Path
import yaml

ROOT = Path(__file__).resolve().parent
def need(ok, msg):
    if not ok:
        raise ValueError(msg)
def digest(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()
def blob(data):
    return hashlib.sha1(b"blob "+str(len(data)).encode()+b"\0"+data).hexdigest()
def load_module(name, path):
    ast.parse(path.read_bytes(), filename=str(path))
    spec=importlib.util.spec_from_file_location(name,path)
    result=importlib.util.module_from_spec(spec)
    spec.loader.exec_module(result)
    return result

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--archive",type=Path,required=True)
    args=parser.parse_args()
    req=json.loads((ROOT/"helper-request.json").read_text())
    need(args.archive.stat().st_size==3914109 and digest(args.archive)==req["generation"]["archive_sha256"],"archive identity")
    need(digest(ROOT/"build_certificate.py")==req["generation"]["generator_sha256"],"input generator identity")
    for path in ("run_hosted.py","build_certificate.py","generate_prefix_pilot.py","reference/clause-witness-replay.py"):
        ast.parse((ROOT/path).read_bytes(),filename=path)
    generation_times={}
    with tempfile.TemporaryDirectory(prefix="prefix-generators-",dir=ROOT) as td:
        temp=Path(td)
        commands=[
          ("input",[sys.executable,"-B",str(ROOT/"build_certificate.py"),"--archive",str(args.archive.resolve()),"--output",str(temp/"input"),"--mode","probes"]),
          ("prefix",[sys.executable,"-B",str(ROOT/"generate_prefix_pilot.py"),"--archive",str(args.archive.resolve()),"--mirror",str(ROOT/"reference/clause-witness-replay.py"),"--candidate-source",str(ROOT/"derived/CornerClauseWitnessReview.lean"),"--output",str(temp/"prefix")])]
        for label,cmd in commands:
            started=time.monotonic()
            done=subprocess.run(cmd,check=True,capture_output=True,text=True,timeout=90)
            generation_times[label]=time.monotonic()-started
            generated=json.loads(done.stdout)
            if label=="input":
                need(generated["positive_monotone_replay_passed"] is True and generated["all_entry_roundtrips_passed"] is True and generated["kernel_checked"] is False,"input generator guards")
            else:
                need(generated["archive_replay_passed"] is True and generated["complete_plan_rows"]==53840 and generated["pilot_rows"]==623 and generated["full_scan_execution_enabled"] is False,"prefix generator guards")
        need((temp/"input/CatalogInput35.lean").read_bytes()==(ROOT/"derived/CatalogInput35.lean").read_bytes(),"exact input regeneration")
        need((temp/"prefix/prefix-interval-plan.json").read_bytes()==(ROOT/"prefix-interval-plan.json").read_bytes(),"exact interval plan regeneration")
        for name in req["prefix_generation"]["generated_sources"]:
            need((temp/"prefix"/(name+".lean")).read_bytes()==(ROOT/"derived"/(name+".lean")).read_bytes(),"exact generated probe "+name)
    driver=load_module("prefix_preflight_driver",ROOT/"run_hosted.py")
    need(driver.request(ROOT)==req,"actual driver request gate")
    need(len(req["modules"])==19 and req["total_theorem_count"]==116 and req["new_theorem_count"]==8 and req["dependency_theorem_count"]==108,"inventory totals")
    names=[n for m in req["modules"] for n in m["declarations"]]
    audit=driver.audit_source(req)
    need(re.findall(r"^#check (\S+)$",audit,re.M)==names and re.findall(r"^#print axioms (\S+)$",audit,re.M)==names and len(set(names))==116,"exact audit names")
    inventory=[]
    for m in req["modules"]:
        data=(ROOT/m["source"]).read_bytes()
        if m.get("source_blob"):
            need(blob(data)==m["source_blob"],"Git source identity "+m["name"])
        inventory.append({"name":m["name"],"bytes":len(data),"sha256":hashlib.sha256(data).hexdigest(),"git_blob":blob(data),"theorems":len(m["declarations"]),"imports":m["imports"]})
    need(driver.COMPILE_SECONDS==1500 and driver.AUDIT_SECONDS==180 and driver.CHARGED_MEMORY_ABORT_KIB==5900000,"runtime bounds")
    need(driver.MODULE_SECONDS==req["resource_policy"]["module_seconds"] and req["resource_policy"]["parallel_compiles"]==1,"serial module policy")
    for failure in req["monitor_only_retry"]["prior_failures"]:
        path=ROOT/failure["raw_receipt_path"]
        need(digest(path)==failure["raw_receipt_sha256"] and blob(path.read_bytes())==failure["raw_receipt_blob"],"preserved failed receipt identity")
        prior=json.loads(path.read_text())
        need(prior["helper_check_passed"] is False and prior["source_sha256"]==driver.MODULE_HASHES,"failed receipt and unchanged proof sources")
        need(all(not row.get("fresh_compile_invoked") for row in prior["compile_ledger"]["modules"] if row["module"] in req["pilot_modules"]),"no prior pilot invoked")
    plan=json.loads((ROOT/"prefix-interval-plan.json").read_text())
    cursor=0
    for b in plan["blocks"]:
        need(b["start"]==cursor and b["end_exclusive"]==cursor+b["count"] and 0<b["count"]<=256 and b["covers"]<=3,"gap-free bounded interval")
        cursor=b["end_exclusive"]
    need(cursor==53840 and len(plan["blocks"])==215 and sum(b["count"] for b in plan["selected_pilots"].values())==623,"complete plan/pilot counts")
    need(plan["full_scan_execution_enabled"] is False,"full scan disabled")
    for m in req["modules"][-3:]:
        need(m["local_imports"]==["CornerDerivedPrefixReview"],"independent probe imports")
    generic=next(m for m in req["modules"] if m["name"]=="CornerDerivedPrefixReview")
    need(generic["local_imports"]==["CornerClauseWitnessReview","CatalogInput35"],"candidate compiler dependency gate")
    original=(ROOT/"reference/accepted-rss-monitor.py").read_text()
    need(hashlib.sha256(original.encode()).hexdigest()=="590bf4c05d17e05758120da863781c2d4b73007b427851eed69f761e33214b84","historical monitor source pin")
    own=driver.process_memory_diagnostics(os.getpid())
    need(isinstance(own["peak_rss_kib"],int) and own["peak_rss_kib"]>0,"real optional VmHWM reader")
    need(driver.CHARGED_MEMORY_ABORT_BYTES==5900000*1024==6041600000
         and driver.EXPECTED_CGROUP_MEMORY_MAX_BYTES==6*1024**3==6442450944,
         "explicit byte units and hard limit")
    saved_paths=(driver.CGROUP_ROOT,driver.PROC_SELF_CGROUP,driver.PROC_SELF_MOUNTINFO)
    saved_read,saved_diagnostics=driver.read_charged_memory,driver.process_memory_diagnostics
    saved_disk_usage=driver.shutil.disk_usage
    fixture_checks=[]
    monitor_checks=[]
    with tempfile.TemporaryDirectory(prefix="charged-memory-fixtures-",dir=ROOT) as td:
        temp=Path(td); cg=temp/"cgroup";cg.mkdir()
        membership=temp/"self-cgroup"; mountinfo=temp/"self-mountinfo"
        driver.CGROUP_ROOT,driver.PROC_SELF_CGROUP,driver.PROC_SELF_MOUNTINFO=cg,membership,mountinfo
        event_text="low 0\nhigh 0\nmax 0\noom 0\noom_kill 0\noom_group_kill 0\n"
        def reset_files():
            membership.write_text("0::/\n")
            mountinfo.write_text("31 22 0:28 / "+str(cg)+" ro - cgroup2 cgroup rw\n")
            (cg/"memory.max").write_text("6442450944\n")
            (cg/"memory.current").write_text("1048576\n")
            (cg/"memory.events").write_text(event_text)
        try:
            reset_files()
            valid=driver.validate_cgroup_memory()
            need(valid["validated"] is True and valid["memory_current_bytes"]==1048576
                 and valid["memory_max_bytes"]==6442450944 and valid["unit"]=="bytes",
                 "private cgroup fixture acceptance")
            fixture_checks.append("valid_private_v2_namespace_and_exact_bytes")
            mutations=[
                ("wrong_namespace",lambda:membership.write_text("0::/host/path\n")),
                ("wrong_mount_root",lambda:mountinfo.write_text("31 22 0:28 /host "+str(cg)+" ro - cgroup2 cgroup rw\n")),
                ("wrong_mount_type",lambda:mountinfo.write_text("31 22 0:28 / "+str(cg)+" ro - tmpfs tmpfs rw\n")),
                ("unlimited_memory_max",lambda:(cg/"memory.max").write_text("max\n")),
                ("wrong_memory_max",lambda:(cg/"memory.max").write_text("6442450943\n")),
                ("missing_memory_current",lambda:(cg/"memory.current").unlink()),
                ("malformed_memory_current",lambda:(cg/"memory.current").write_text("max\n")),
                ("negative_memory_current",lambda:(cg/"memory.current").write_text("-1\n")),
                ("incomplete_memory_events",lambda:(cg/"memory.events").write_text("low 0\n")),
            ]
            for label,mutate in mutations:
                reset_files();mutate()
                rejected=False
                try:driver.validate_cgroup_memory()
                except (OSError,UnicodeError,ValueError):rejected=True
                need(rejected,"required measurement must fail closed: "+label)
                fixture_checks.append(label+"_rejected")
            reset_files()
            # Run a small synthetic process through the actual monitor. No Lean
            # compiler is invoked; all required charged samples are fixture data.
            fake=temp/"synthetic-process.py"
            fake.write_text("#!"+sys.executable+"\nimport pathlib,sys,time\na=sys.argv\npathlib.Path(a[a.index('-o')+1]).write_bytes(b'synthetic-object')\ntime.sleep(0.55)\n")
            fake.chmod(0o700)
            source=temp/"Synthetic.lean";source.write_text("-- Synthetic monitor input; Lean is not invoked.\n")
            driver.shutil.disk_usage=lambda path:saved_disk_usage(path)._replace(free=driver.RESERVE_BYTES+1048576)
            for label in ("guard_trip","missing_midrun","large_rss_diagnostic_only","missing_before_start"):
                out=temp/label;out.mkdir();(out/"build").mkdir()
                calls=[0]
                def sample_fixture():
                    calls[0]+=1
                    if label=="missing_before_start" or (label=="missing_midrun" and calls[0]>=3):
                        raise ValueError("synthetic required measurement unavailable")
                    if label=="guard_trip" and calls[0]>=3:
                        return driver.CHARGED_MEMORY_ABORT_BYTES+1024
                    return 1048576
                driver.read_charged_memory=sample_fixture
                driver.process_memory_diagnostics=lambda pid:{"peak_rss_kib":7000000,"rss_anon_kib":32}
                row=driver.compile_one(str(fake),"Synthetic",source,out,dict(os.environ),3,time.monotonic()+3)
                if label=="large_rss_diagnostic_only":
                    need(row["stopped_for"] is None and row["exit_code"]==0
                         and row["charged_memory_measurements_valid"] is True
                         and row["peak_rss_kib"]==7000000,"large diagnostic RSS must not stop process")
                else:
                    reason="charged_memory_limit" if label=="guard_trip" else "charged_memory_measurement_unavailable"
                    need(row["stopped_for"]==reason and row["kernel_compile_success"] is False,
                         "synthetic charged-memory stop: "+label+" "+json.dumps(row))
                    need(not (out/"build/Synthetic.olean").exists(),"no stopped object accepted")
                    if label=="missing_before_start":
                        need(row["fresh_compile_invoked"] is False,"unavailable initial sample must prevent launch")
                    else:
                        need(row["fresh_compile_invoked"] is True and (out/"Synthetic.unaccepted.olean").exists(),
                             "stopped synthetic object quarantined")
                monitor_checks.append({"case":label,"used_lean":False,"disk_availability_fixture":True,"stopped_for":row["stopped_for"],
                    "sample_count":row["charged_memory_sample_count"],"sampled_charged_bytes":row["cgroup_memory_current_max_sampled_bytes"],
                    "diagnostic_peak_rss_kib":row["peak_rss_kib"],"fresh_process_invoked":row["fresh_compile_invoked"],
                    "unaccepted_object_quarantined":(out/"Synthetic.unaccepted.olean").exists()})
        finally:
            driver.CGROUP_ROOT,driver.PROC_SELF_CGROUP,driver.PROC_SELF_MOUNTINFO=saved_paths
            driver.read_charged_memory,driver.process_memory_diagnostics=saved_read,saved_diagnostics
            driver.shutil.disk_usage=saved_disk_usage
    need(driver.CHARGED_MEMORY_ABORT_KIB==5900000 and driver.request(ROOT)==req,"production policy unchanged after fixtures")
    subprocess.run(["bash","-n",str(ROOT/"run_hosted.sh")],check=True,timeout=5)
    shell=(ROOT/"run_hosted.sh").read_text()
    need("--memory 6g --cpus 2" in shell and "--network none --read-only" in shell and "--cgroupns=private" in shell,"container resource and network bounds")
    workflow=yaml.load((ROOT/"workflow.yml").read_text(),Loader=yaml.BaseLoader)
    publication=req["publication"]
    need(workflow["permissions"]=={"contents":"read"},"workflow token")
    need(workflow["on"]["push"]["branches"]==[publication["branch"]] and workflow["on"]["push"]["paths"]==[publication["workflow_path"],publication["remote_packet"]+"/**"],"workflow branch/path triggers")
    job=workflow["jobs"]["helpers"]
    need(job["env"]["PACKET"]==publication["remote_packet"] and job["runs-on"]=="ubuntu-24.04" and job["timeout-minutes"]=="80","workflow execution bounds")
    for step in job["steps"]:
        if "uses" in step:
            need(re.fullmatch(r"actions/(?:checkout|upload-artifact)@[0-9a-f]{40}",step["uses"]) is not None,"action commit pin")
    checkout=next(x for x in job["steps"] if x["name"]=="Read this exact verification request")
    need(checkout["with"]["ref"]=="${{ github.sha }}" and checkout["with"]["persist-credentials"]=="false" and publication["remote_packet"] in checkout["with"]["sparse-checkout"],"exact evidence checkout")
    finalizer=next(x for x in job["steps"] if x["name"]=="Finalize a fail-closed helper receipt")
    need(finalizer["if"]=="always()" and "MAX_RECEIPT_BYTES = 512 * 1024" in finalizer["run"] and "HELPER_RECEIPT_BASE64=" in finalizer["run"],"bounded fail-closed receipt")
    ast.parse(finalizer["run"].split("python3 -I - <<'PY'\n",1)[1].rsplit("\nPY",1)[0],filename="finalizer.py")
    upload=job["steps"][-1]
    need(upload["if"]=="always()" and upload["with"]["if-no-files-found"]=="error" and upload["with"]["name"].startswith("c3333-catalog-derived-prefix-probes-"),"always-preserved diagnostics")
    paths=["run_hosted.py","run_hosted.sh","helper-request.json","source-provenance.json","build_certificate.py","generate_prefix_pilot.py","prefix-interval-plan.json","workflow.yml","reference/pinned-statement.lean","reference/lake-manifest.json","reference/clause-witness-replay.py","reference/accepted-rss-monitor.py","README.md","preflight.py","prior-pilot-v1-receipt.json","prior-pilot-v2-receipt.json"]
    receipt={"kind":"bounded_clause_derived_prefix_pilot_preflight","created_utc":datetime.now(timezone.utc).isoformat(),"all_preflight_checks_passed":True,"source_policy_passed":True,"driver_request_consistency_passed":True,"exact_source_hashes_sizes_and_git_blobs_passed":True,"import_topology_and_candidate_gate_passed":True,"audit_inventory_passed":True,"workflow_yaml_and_finalizer_python_passed":True,"shell_syntax_passed":True,"fresh_serial_compilation_policy_passed":True,"charged_memory_reader_fixture_checks":fixture_checks,"synthetic_charged_memory_monitor_checks":monitor_checks,"live_container_cgroup_validation_performed_locally":False,"runtime_private_cgroup_validation_required":True,"exact_archive_input_plan_and_probe_regeneration_passed":True,"generation_elapsed_seconds":generation_times,"complete_gap_free_plan_rows":53840,"complete_plan_blocks":215,"pilot_rows":623,"module_count":19,"theorem_count":116,"new_theorem_count":8,"dependency_theorem_count":108,"expected_audit_source_sha256":hashlib.sha256(audit.encode()).hexdigest(),"modules":inventory,"controls":[{"path":p,"bytes":(ROOT/p).stat().st_size,"sha256":digest(ROOT/p),"git_blob":blob((ROOT/p).read_bytes())} for p in paths],"new_lean_modules_compiled":False,"full_kernel_scan_launched":False,"hosted_job_started":False,"official_checked":False,"full_root_accepted":False,"publication_ready":False,"scope":"Executed source/data preparation and synthetic non-Lean charged-memory checks only. No proof acceptance is claimed."}
    (ROOT/"preflight-receipt.json").write_text(json.dumps(receipt,indent=2)+"\n")
    print(json.dumps({k:v for k,v in receipt.items() if k not in ("modules","controls")},indent=2))
if __name__=="__main__":
    main()
