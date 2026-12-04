#!/usr/bin/env python3
"""Execute preparation gates and a synthetic RSS-guard check, never Lean."""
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
    need(driver.COMPILE_SECONDS==1500 and driver.AUDIT_SECONDS==180 and driver.PROCESS_RSS_ABORT_KIB==4500000,"runtime bounds")
    need(driver.MODULE_SECONDS==req["resource_policy"]["module_seconds"] and req["resource_policy"]["parallel_compiles"]==1,"serial module policy")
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
    need(hashlib.sha256(original.encode()).hexdigest()=="590bf4c05d17e05758120da863781c2d4b73007b427851eed69f761e33214b84","accepted monitor source pin")
    a=original.index("def peak_rss(");b=original.index("def compile_one(",a);c=original.index("\ndef ",b+5)
    expected_peak=original[a:b].strip()
    expected_compile=original[b:c].replace("B.","").replace('R["process_rss_abort_kib"]',"PROCESS_RSS_ABORT_KIB").replace("need(","require(").replace('"fresh_kernel_compilation_performed":True,','"fresh_kernel_compilation_performed":pid is not None,\n        "compilation_mode":"fresh_source","fresh_compile_invoked":pid is not None,').strip()
    need(inspect.getsource(driver.peak_rss).strip()==expected_peak and inspect.getsource(driver.compile_one).strip()==expected_compile,"bounded accepted monitor adaptation")
    own_rss=driver.peak_rss(os.getpid())
    need(isinstance(own_rss,int) and own_rss>0,"real /proc VmHWM reader")
    # Exercise the transplanted guard with a synthetic process, not Lean.
    with tempfile.TemporaryDirectory(prefix="rss-guard-integration-",dir=ROOT) as td:
        temp=Path(td);(temp/"build").mkdir()
        fake=temp/"synthetic-process.py"
        fake.write_text("#!"+sys.executable+"\nimport pathlib,sys,time\na=sys.argv\npathlib.Path(a[a.index('-o')+1]).write_bytes(b'synthetic-unaccepted-object')\npayload=bytearray(16*1024*1024)\ntime.sleep(5)\n")
        fake.chmod(0o700)
        source=temp/"Synthetic.lean";source.write_text("-- Synthetic guard input; Lean is not invoked.\n")
        original_guard=driver.PROCESS_RSS_ABORT_KIB
        try:
            driver.PROCESS_RSS_ABORT_KIB=1
            row=driver.compile_one(str(fake),"Synthetic",source,temp,dict(os.environ),3,time.monotonic()+3)
        finally:
            driver.PROCESS_RSS_ABORT_KIB=original_guard
        need(row["stopped_for"]=="process_rss_limit" and row["kernel_compile_success"] is False and row["fresh_compile_invoked"] is True and isinstance(row["peak_rss_kib"],int) and row["peak_rss_kib"]>1,"synthetic RSS guard abort")
        need(not (temp/"build/Synthetic.olean").exists(),"no stopped object accepted")
        monitor_probe={"used_lean":False,"configured_test_guard_kib":1,"production_guard_kib":original_guard,"stopped_for":row["stopped_for"],"observed_peak_rss_kib":row["peak_rss_kib"],"kernel_compile_success":False,"fresh_process_invoked":row["fresh_compile_invoked"],"unaccepted_object_quarantined":(temp/"Synthetic.unaccepted.olean").exists(),"stopped_object_absent_from_build":True}
    need(driver.PROCESS_RSS_ABORT_KIB==4500000 and driver.request(ROOT)==req,"production policy unchanged after synthetic probe")
    subprocess.run(["bash","-n",str(ROOT/"run_hosted.sh")],check=True,timeout=5)
    shell=(ROOT/"run_hosted.sh").read_text()
    need("--memory 6g --cpus 2" in shell and "--network none --read-only" in shell,"container resource and network bounds")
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
    paths=["run_hosted.py","run_hosted.sh","helper-request.json","source-provenance.json","build_certificate.py","generate_prefix_pilot.py","prefix-interval-plan.json","workflow.yml","reference/pinned-statement.lean","reference/lake-manifest.json","reference/clause-witness-replay.py","reference/accepted-rss-monitor.py","README.md","preflight.py"]
    receipt={"kind":"bounded_clause_derived_prefix_pilot_preflight","created_utc":datetime.now(timezone.utc).isoformat(),"all_preflight_checks_passed":True,"source_policy_passed":True,"driver_request_consistency_passed":True,"exact_source_hashes_sizes_and_git_blobs_passed":True,"import_topology_and_candidate_gate_passed":True,"audit_inventory_passed":True,"workflow_yaml_and_finalizer_python_passed":True,"shell_syntax_passed":True,"fresh_serial_compilation_policy_passed":True,"accepted_rss_monitor_adaptation_verified":True,"synthetic_rss_guard_integration_check":monitor_probe,"exact_archive_input_plan_and_probe_regeneration_passed":True,"generation_elapsed_seconds":generation_times,"complete_gap_free_plan_rows":53840,"complete_plan_blocks":215,"pilot_rows":623,"module_count":19,"theorem_count":116,"new_theorem_count":8,"dependency_theorem_count":108,"expected_audit_source_sha256":hashlib.sha256(audit.encode()).hexdigest(),"modules":inventory,"controls":[{"path":p,"bytes":(ROOT/p).stat().st_size,"sha256":digest(ROOT/p),"git_blob":blob((ROOT/p).read_bytes())} for p in paths],"new_lean_modules_compiled":False,"full_kernel_scan_launched":False,"hosted_job_started":False,"official_checked":False,"full_root_accepted":False,"publication_ready":False,"scope":"Executed source/data preparation and a synthetic non-Lean guard check only. No proof acceptance is claimed."}
    (ROOT/"preflight-receipt.json").write_text(json.dumps(receipt,indent=2)+"\n")
    print(json.dumps({k:v for k,v in receipt.items() if k not in ("modules","controls")},indent=2))
if __name__=="__main__":
    main()
