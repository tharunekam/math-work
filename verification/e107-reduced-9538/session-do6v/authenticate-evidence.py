#!/usr/bin/env python3
"""Authenticate immutable E107 stock and original hosted residual artifacts.
This audit rehashes evidence; it is not a new official Lean checker execution.
"""
from pathlib import Path
import json, hashlib, re, datetime, shutil, os
ROOT = Path(__file__).resolve().parent
WORK = ROOT.parents[2]
PIN = "2c5ca191a5326ece13f334c262bce79f8d816863"
EVENT = "7f4de5a3cebf18f726dabd28ffbdbf54434ecde3"
ALLOWED = {"propext","Classical.choice","Quot.sound"}
def sha(data): return hashlib.sha256(data).hexdigest()
def blob(data): return hashlib.sha1(b"blob "+str(len(data)).encode()+b"\0"+data).hexdigest()
def record(path):
    b=path.read_bytes();return {"bytes":len(b),"sha256":sha(b),"git_blob":blob(b)}
def checked(path,expected):
    got=record(path)
    for key in ["bytes","sha256","git_blob"]:
        if key in expected: assert got[key]==expected[key], (str(path),key,got[key],expected[key])
    return got
def read(path): return json.loads(path.read_text())
planpath=ROOT/"inputs/plan.json";plan=read(planpath)
checked(planpath,{"git_blob":"c206bee56200929899c2c6421a615455114c62bd"})
checked(ROOT/"inputs/run-shard.py",{"git_blob":"f07e3503a9700f41260957d093bd8fa50759ad7a"})
assert plan["source_commit"]==PIN and set(plan["allowed_axioms"])==ALLOWED
assert not plan["official_checker_run"] and not plan["registered_problem_solved"]
download=read(ROOT/"download-authentication.json")
base_names=[x["module"] for x in plan["base_modules"]]
base_lookup={x["module"]:x for x in plan["base_modules"]}
residual_lookup={x["name"]:x for x in plan["residual_modules"]}
base_axiom_names=[f"OMA.E107CompactProof.b{i}" for i in range(49)]
base_axiom_names+=["OMA.E107CompactProof.allBlocks","OMA.E107CompactProof.packedRows_eq","E107Optimized.LazyResolution.valid_of_reader_case","E107Copy91.certified","E107MaskCutA639.combine_holds","E107MaskCutA639.start","E107MaskCutA639.extend","E107MaskCutA639.finalize"]
common_objects={m:{} for m in base_names}; all_indices=[]; all_modules=[]; reports=[]
for a in download:
    n=a["shard"];r=ROOT/"residual-shards"/str(n)
    checked(ROOT/"original-artifacts"/f"shard-{n}.zip",{"bytes":a["expected_bytes"],"sha256":a["sha256"]})
    prefix=f"/home/runner/work/math-work/math-work/hosted-results/shard-{n}/"
    def resolve(rec):
        path=rec["path"]; assert path.startswith(prefix),path
        p=r/path[len(prefix):]; assert p.is_relative_to(r)
        return p
    def checkrec(rec): return checked(resolve(rec),rec)
    inventory=read(r/"wrapper-files.json")
    for rel,rec in inventory["files"].items():
        assert rec["path"]==prefix+rel
        checked(r/rel,rec)
    actual={p.relative_to(r).as_posix() for p in r.rglob("*") if p.is_file()}
    assert actual==set(inventory["files"])|{"wrapper-files.json","SHA256SUMS"}
    for line in (r/"SHA256SUMS").read_text().splitlines():
        digest,rel=line.split(maxsplit=1);rel=rel.removeprefix("*").removeprefix("./")
        assert ".." not in Path(rel).parts and not Path(rel).is_absolute()
        checked(r/rel,{"sha256":digest})
    start=read(r/"shard-start.json");end=read(r/"shard-complete.json")
    assert start["source_commit"]==end["source_commit"]==PIN
    assert start["event_sha"]==end["event_sha"]==EVENT
    assert start["shard"]==end["shard"]==n and end["status"]=="PASS"
    assert not start["official_checker_run"] and not end["official_checker_run"]
    assert not start["registered_problem_solved"] and not end["registered_problem_solved"]
    for key in ["modules","indices","references"]: assert end[key]==plan["shards"][n][key]
    assert end["base_modules"]==base_names
    assert start["toolchain"]==plan["toolchain"]
    for k,filename in [("plan","plan.json"),("wrapper","run-shard.py"),("driver","verify.py")]:
        checked(r/"proof/inputs"/filename,start[k])
    assert (r/"proof/inputs/plan.json").read_bytes()==planpath.read_bytes()
    assert (r/"proof/inputs/run-shard.py").read_bytes()==(ROOT/"inputs/run-shard.py").read_bytes()
    checked(r/"proof/inputs/verify.py",plan["reviewed_driver"])
    checked(r/"proof/inputs/batches.json",plan["batch_manifest"])
    batches=read(r/"proof/inputs/batches.json")
    assert len(batches["batches"])==38 and len(batches["prior"])==182
    assert {b["name"]:b for b in batches["batches"] if b["name"] not in {"E107SupportBatchA63900","E107SupportBatchA63937"}}==residual_lookup
    for rec in start["setup_files"].values(): checkrec(rec)
    assert (r/"lean-version.txt").read_text().strip()==plan["toolchain"]["version"]
    assert re.fullmatch(r".*lean-4\.33\.1-linux\.tar\.zst: OK",(r/"toolchain-archive-check.log").read_text().strip())
    for name in ["lean","leanchecker"]:
        assert start["installed_binaries"][name]["sha256"]==plan["toolchain"][name+"_binary_sha256"]
        checked(WORK/"lean-4.33.1-linux/bin"/name,start["installed_binaries"][name])
    lines=(r/"native-binaries.sha256").read_text().splitlines()
    assert len(lines)==2
    for line,name in zip(lines,["lean","leanchecker"]):
        assert line.split()[0]==plan["toolchain"][name+"_binary_sha256"]
    checkrec(end["start_receipt"])
    def command(c):
        assert c["exit"]==0 and not c.get("timed_out",False) and c["no_error_diagnostic"] is True
        for name in ["stdout","stderr","resources"]:checkrec(c[name])
        raw="".join(resolve(c[k]).read_text() for k in ["stdout","stderr"])
        assert re.search(r"(^|\n).*\b(?:error|warning):",raw) is None
    def axioms(c,names,module):
        command(c);checkrec(c["audit_source"])
        src=resolve(c["audit_source"]).read_text()
        assert src=="import "+module+"\n\n"+"".join("#print axioms "+name+"\n" for name in names)
        raw=resolve(c["stdout"]).read_text()
        named={}
        for name,ax in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",raw):
            assert name not in named
            named[name]=[x.strip() for x in ax.split(",") if x.strip()]
        for name in re.findall(r"'([^']+)' does not depend on any axioms",raw):
            assert name not in named;named[name]=[]
        assert set(named)==set(names) and named==c["named_axioms"]
        assert all(set(ax)<=ALLOWED for ax in named.values())
        return named
    assert set(end["module_receipts"])==set(base_names+end["modules"])
    module_report=[]
    for module,rec in end["module_receipts"].items():
        checkrec(rec);receipt=read(resolve(rec))
        assert receipt["status"]=="PASS" and receipt["module"]==module
        expected=base_lookup.get(module,residual_lookup.get(module))
        assert expected is not None
        source=r/"proof/base"/(module+".lean")
        checked(source,expected);checked(source,receipt["source"])
        assert receipt["source"]["source_commit"]==PIN
        phases=["compile","kernel"]+([] if module in base_lookup else ["axioms"])
        assert [c["phase"] for c in receipt["commands"]]==phases
        for c in receipt["commands"]:
            command(c)
            assert read(r/"proof/evidence/commands"/(module+"."+c["phase"]+".json"))==c
        compile_cmd=receipt["commands"][0]["command"]
        assert "-DwarningAsError=true" in compile_cmd and compile_cmd[-1]==module+".lean"
        assert receipt["commands"][1]["command"][-2:]==["-v",module]
        named=axioms(receipt["commands"][-1],[module+".refuted"],module) if module not in base_lookup else None
        obj=checkrec(receipt["object"])
        if module in base_lookup:common_objects[module][str(n)]=obj["sha256"]
        else:module_report.append({"module":module,"source":record(source),"object":obj,"axioms":named,"receipt":record(resolve(rec))})
    basec=read(resolve(end["base_axiom_receipt"]));checkrec(end["base_axiom_receipt"]);axioms(basec,base_axiom_names,"E107MaskCutA639")
    all_indices+=end["indices"];all_modules+=end["modules"]
    reports.append({"shard":n,"status":"PASS","files_authenticated":len(inventory["files"]),"module_count":len(end["modules"]),"indices_count":len(end["indices"]),"references":end["references"],"zip":a,"complete_receipt":record(r/"shard-complete.json"),"modules":module_report})
assert len(all_modules)==len(set(all_modules))==36
assert set(all_modules)==set(residual_lookup)
assert len(all_indices)==len(set(all_indices))==742
assert sum(r["references"] for r in reports)==3129807
excluded=[i for e in plan["excluded_native_passes"] for i in e["indices"]]
prior=batches["prior"]
assert len(excluded)==len(set(excluded))==66 and len(prior)==len(set(prior))==182
assert len(set(all_indices+excluded+prior))==990 and sorted(all_indices+excluded+prior)==list(range(990))
mismatches={m:hashes for m,hashes in common_objects.items() if len(set(hashes.values()))!=1}
assert not mismatches,mismatches
stock=WORK/"e107-stock-semantic-r2";config=read(stock/"stock/config.json")
pre=read(stock/"preflight/preflight.json");post=read(stock/"stock/final-source-integrity.json")
assert pre["bindings"]==post["bindings"] and pre["candidate"]==post["candidate"]==config["candidate_commit"]
stock_inputs={}
for path,binding in pre["bindings"].items():stock_inputs[path]=checked(stock/"stock/inputs"/path,binding)
result=read(stock/"stock/01-semantic-r2/result.json");verdict=read(stock/"stock/01-semantic-r2/verdict.json")
assert result["exit_code"]==0 and verdict["verdict"]=="accepted" and verdict["ok"] is True
assert result["source"]==config["sources"][0]
for name,rec in result["raw_artifacts"].items():checked(stock/"stock/01-semantic-r2"/name,rec)
assert (stock/"stock/01-semantic-r2/check.exit").read_text().strip()=="0"
assert set(result["diagnostic_audit"]["axioms"])<=ALLOWED
assert result["diagnostic_audit"]["guard"]["data"]=="OMA guard: ok"
check=config["checks"][0]
for k in ["target","theorem","type","imports"]:assert verdict[k]==check[k]
assert len(verdict["hypotheses"])==check["hypotheses_count"]==4
assert record(stock/"setup/candidate-inputs/commit.raw")["sha256"]==config["candidate_construction"]["commit_raw_sha256"]
commitraw=(stock/"setup/candidate-inputs/commit.raw").read_bytes()
assert hashlib.sha1(b"commit "+str(len(commitraw)).encode()+b"\0"+commitraw).hexdigest()==config["candidate_commit"]
deps=read(stock/"stock/dependencies.json")
assert deps["formal_commit"]==config["formal_commit"] and deps["package_commits"]["mathlib"]==config["mathlib_commit"]
report={"session":"sess-20261211-2233-do6v","observed_utc":datetime.datetime.now(datetime.timezone.utc).isoformat(),"status":"PASS","scope":"Independent authentication of original hosted evidence; not a new official checker run.","source_commit":PIN,"event_sha":EVENT,"plan":record(planpath),"wrapper":record(ROOT/"inputs/run-shard.py"),"coverage":{"hosted_modules":36,"hosted_cases":742,"parent_references":3129807,"excluded_cases":66,"complement_cases":182,"union_cases":990},"shards":reports,"common_objects_identical_across_all_eight_shards":True,"common_objects":common_objects,"stock":{"candidate":config["candidate_commit"],"upstream_base":config["upstream_base"],"source":result["source"],"verdict":record(stock/"stock/01-semantic-r2/verdict.json"),"exit_code":0,"verdict_value":"accepted","axioms":result["diagnostic_audit"]["axioms"],"trusted_inputs":stock_inputs,"formal_commit":deps["formal_commit"],"mathlib_commit":deps["package_commits"]["mathlib"],"is_conditional_reduction":True},"runtime":{"disk":dict(zip(["total","used","free"],shutil.disk_usage(WORK))),"memory":Path("/proc/meminfo").read_text(),"compiler":record(WORK/"lean-4.33.1-linux/bin/lean"),"leanchecker":record(WORK/"lean-4.33.1-linux/bin/leanchecker")},"official_checker_reexecuted":False,"registered_target_accepted":False}
(ROOT/"authenticated-evidence.json").write_text(json.dumps(report,indent=2)+"\n")
print(json.dumps({k:report[k] for k in ["session","status","coverage","common_objects_identical_across_all_eight_shards","official_checker_reexecuted","registered_target_accepted"]},indent=2))
print("REPORT",json.dumps(record(ROOT/"authenticated-evidence.json")))
