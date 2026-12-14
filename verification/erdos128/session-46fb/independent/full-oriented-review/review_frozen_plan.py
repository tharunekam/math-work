#!/usr/bin/env python3
"""Review actual 24-shard frozen plan and 25 requests against immutable source bytes.
Read-only Git access, no generated Lean execution and no ref/object writes.
"""
from pathlib import Path
from hashlib import sha256,sha1
import argparse,importlib.util,json,subprocess,sys,tarfile,time
sys.dont_write_bytecode=True
PREFIX="verification/erdos128/session-46fb"
CONTROL=PREFIX+"/shards/full-d2"
NAMESPACE="E128Session46fb.D2Full"
BASE="f1df7857205cbd7326bfcd2f5c56e11cb6ba00b4"
SOURCE="f51b76cd5094565d00a3b5bfe40149cb6cbe7d4c"
TREE="f92fd0bb21e6f80529a1d83eb52ae81f64b833d5"
ARCHIVE_SHA="17f9171dd2bddccfb12dc7cd6ad219ac5a55dea2d1e171a0344a4c93a8c1238c"
MANIFEST_SHA="87a1f6fe6b2a876308d0b38d1042f9e3af7092e473e59eacb41814afbfa40780"
BINDING="6858a261082cba00d4f29b0a8c3205a3b5031bdc8e314681623e9c2b625df944"
HARNESS_FILES={"common.py","pins.json","originals.json","compact14.json","schema.py","contracts.py","prepare.py","run.py","freeze.py","remote_publish.py"}
ADAPTER_FILES={"artifact_index.py","assemble.py","build_plan.py","build_workflow.py","bundles.py","control.py","download_bundles.py","final_receipt.py","materialize.py","persist_receipts.py","source.py"}
PINS={"materialize.py":"5449247b5c42b979a7b747cad18b093a06fd4b95191eaa364fc785795b657074",
      "build_plan.py":"ff704bd36ab850d94bcbb48a5ea842327efa21d8ceb1575d6c9363c16927f410"}
def req(x,m):
 if not x:raise ValueError(m)
def bind(b):return {"bytes":len(b),"sha256":sha256(b).hexdigest(),"git_blob":sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()}
def check(b,e):req(bind(b)=={k:e[k]for k in ("bytes","sha256","git_blob")},"byte binding differs")
def unique(pairs):
 d={}
 for k,v in pairs:req(k not in d,"duplicate JSON key");d[k]=v
 return d
def bad(x):raise ValueError("nonfinite JSON")
def decode(b):return json.loads(b,object_pairs_hook=unique,parse_constant=bad)
def git(repo,*args):
 p=subprocess.run(["git","-C",str(repo),*args],stdout=subprocess.PIPE,stderr=subprocess.PIPE,timeout=60)
 req(p.returncode==0,"read-only Git failure: "+p.stderr.decode(errors="replace"));return p.stdout

def main():
 parser=argparse.ArgumentParser(description=__doc__)
 for n in ("repository","plan","requests","manifest","archive","output"):parser.add_argument("--"+n,type=Path,required=True)
 parser.add_argument("--control-commit",required=True)
 a=parser.parse_args();start=time.perf_counter();repo=a.repository.resolve()
 req(len(a.control_commit)==40 and all(c in "0123456789abcdef"for c in a.control_commit),"immutable control commit")
 cache={}
 def control(path):
  if path not in cache:cache[path]=git(repo,"show",a.control_commit+":"+path)
  return cache[path]
 planraw=a.plan.read_bytes();plan=decode(planraw);manifestraw=a.manifest.read_bytes()
 req(sha256(manifestraw).hexdigest()==MANIFEST_SHA,"exact source manifest")
 manifest=decode(manifestraw);archive=a.archive.read_bytes();req(sha256(archive).hexdigest()==ARCHIVE_SHA,"exact source archive")
 req((plan["source_base_commit"],plan["source_commit"],plan["source_tree"])==(BASE,SOURCE,TREE),"derived source identity")
 req(plan["kind"]=="E128_D2_FULL_SHARDS"and plan["scope"]=="full_d2_core"and plan["seed_path"]==[]and plan["domain_binding"]==BINDING,"full empty-root plan")
 req((plan["leaf_count"],plan["branch_count"],plan["group_count"])==(1272,1271,40),"plan coverage")
 req(plan["whole_domain_binding"]is True and plan["full_D2_donor_proved"]is False and plan["registered_stock_verdict"]is None,"candidate plan has no proof verdict")
 req(plan["workflow_path"]==".github/workflows/erdos128-d2-full-session-46fb.yml"and plan["plan_path"]==CONTROL+"/plans/full-d2.json","exact control paths")
 req({Path(e["path"]).name for e in plan["harness_files"]}==HARNESS_FILES and len(plan["harness_files"])==len(HARNESS_FILES),"complete distinct harness binding")
 harness=repo/PREFIX/"harness"
 for e in plan["harness_files"]:
  req(e["path"]==PREFIX+"/harness/"+Path(e["path"]).name,"harness scope")
  raw=control(e["path"]);check(raw,e);req((repo/e["path"]).read_bytes()==raw,"executed schema source differs from immutable control")
  if Path(e["path"]).name=="remote_publish.py":req(sha256(raw).hexdigest()=="f2b503cc5b9dc62182dd1ab5ba72108168151b54a39d497e48e2fdaa4deba4ea","previously reviewed publisher changed")
 req({Path(e["path"]).name for e in plan["adapter_files"]}==ADAPTER_FILES and len(plan["adapter_files"])==len(ADAPTER_FILES),"complete distinct final adapter binding")
 for e in plan["adapter_files"]:
  req(e["path"]==CONTROL+"/"+Path(e["path"]).name,"adapter scope")
  raw=control(e["path"]);check(raw,e)
  if Path(e["path"]).name in PINS:req(sha256(raw).hexdigest()==PINS[Path(e["path"]).name],"reviewed planner/materializer revision")
 for key,name in (("pins","pins.json"),("original_inputs","originals.json"),("compact14_inputs","compact14.json")):
  check(control(PREFIX+"/harness/"+name),plan[key])
 sys.path.insert(0,str(harness));import schema
 source_control=plan["source_materialization"]
 for k in ("request","commit_payload","materializer"):check(control(source_control[k]["path"]),source_control[k])
 source_request=decode(control(source_control["request"]["path"]))
 req(source_request["derived_commit"]==SOURCE and source_request["derived_tree"]==TREE and source_request["base_commit"]==BASE,"materialization identity")
 req(sha256(control(source_control["request"]["path"])).hexdigest()=="09393f2d625679b3e41e3e3ff95809e37ce3adf794a363387690995cd875d958","exact independently reviewed source request")
 check(manifestraw,plan["generation_manifest"]);check(manifestraw,plan["decoded_generation_manifest"])
 inventory={e["path"]:e for e in manifest["files"]};contents={}
 with tarfile.open(a.archive,"r:gz")as tf:
  for member in tf:
   req(member.name in inventory and member.name not in contents and member.isfile(),"archive inventory")
   data=tf.extractfile(member).read();check(data,inventory[member.name]);contents[member.name]=data
 req(set(contents)==set(inventory),"archive source closure")
 virtual_cache={}
 def virtual(path):
  if path in contents:return contents[path]
  if path not in virtual_cache:virtual_cache[path]=git(repo,"show",BASE+":"+path)
  return virtual_cache[path]
 fixed=schema.originals()+schema.borrowed_dependencies({"dependency_profile":"compact14_1a4f_054d3f13"})[0]
 common=[e["module"]for e in fixed]+[e["module"]for e in manifest["common_modules"]]
 req(plan["common_modules"]==common and len(common)==14 and plan["common_theorems"]==manifest["common_theorems"],"common closure/theorem coverage")
 leaves=[NAMESPACE+f"Leaf{i:04d}"for i in range(1272)]
 new=[NAMESPACE+f"Group{i:04d}"for i in range(40)]+[NAMESPACE+"Root","E128Session46fb.TwoRows",NAMESPACE+"Result"]
 req(plan["assembly"]["imported_modules"]==sorted(common+leaves)and plan["assembly"]["new_modules"]==new,"exact final import/new-module closure")
 shards=plan["shards"];req([s["id"]for s in shards]==[f"s{i:02d}"for i in range(24)],"exact 24 shards")
 assignments={s["id"]:s for s in manifest["shards"]}
 req(sorted(i for s in shards for i in s["leaf_ids"])==list(range(1272)),"full disjoint leaf coverage")
 receipts=[];shared=None;audited_sources=set()
 suffixes=["rows_match","betas_match","system_match","literal_checked","checked","sound"]
 for spec in shards+[plan["assembly"]]:
  role=spec.get("id","assembly");final=role=="assembly"
  if not final:
   req(spec["leaf_ids"]==assignments[role]["leaf_ids"]and len(spec["leaf_ids"])==53,"actual shard manifest partition")
   req(spec["exports"]==common+[leaves[i]for i in spec["leaf_ids"]],"exact shard exports")
  req(spec["request"]["path"]==CONTROL+"/requests/"+role+".json","exact request target")
  raw=(a.requests/(role+".json")).read_bytes();check(raw,spec["request"]);r=decode(raw);schema.validate_request(r)
  req((r["source_commit"],r["source_tree"])==(SOURCE,TREE),"frozen request source identity")
  expectedmods=common+leaves+new if final else spec["exports"]
  req([e["module"]for e in r["modules"]]==expectedmods,"complete ordered request modules")
  req(r["modules"][:len(fixed)]==fixed,"exact original and borrowed dependency pins")
  req(shared is None or r["modules"][:len(common)]==shared,"common source bytes differ between requests");shared=r["modules"][:len(common)]
  req(r["spec_path"]==CONTROL+"/specs/"+role+".json","immutable spec path")
  specdata=decode(virtual(r["spec_path"]));req(r["spec"]==specdata,"spec differs from actual source")
  req(r["spec"]["mode"]==("full_d2_endpoint"if final else"support_lemma"),"exact request endpoint mode")
  required=set(plan["common_theorems"])
  if final:
   required|={NAMESPACE+f"Group{i//32:04d}.node{i:05d}"for i in range(1271)}
   required|={NAMESPACE+"Root.core","E128Session46fb.TwoRows.literalCoreRows","E128Session46fb.TwoRows.literalCoreRow_of_sparse",NAMESPACE+"Result.donor",NAMESPACE+"Result.rows"}
   req((r["spec"]["donor_theorem"],r["spec"]["transfer_theorem"],r["spec"]["transfer_selector"])==(NAMESPACE+"Result.donor",NAMESPACE+"Result.rows","explicit_rows"),"original donor/row target")
   expectedguard=manifest["assembly_contract_theorems"]
  else:
   required|={leaves[i]+"."+s for i in spec["leaf_ids"]for s in suffixes}
   expectedguard=[f"E128Expected46fb.full_d2_cell{i:04d}_type"for i in spec["leaf_ids"]]
  req(set(r["theorems"])==required and len(r["theorems"])==len(required),"complete distinct named theorem coverage")
  req(r["contract"]["theorems"]==expectedguard,"literal guard theorem coverage")
  contractpath=CONTROL+"/contracts/"+role+".lean"
  req(r["spec"]["contract_path"]==contractpath and r["contract"]["content"].encode()==virtual(contractpath),"actual original/source literal contract bytes")
  dp=[r["spec_path"]]+r["spec"].get("data",[])+([]if final else[contractpath]);dp=list(dict.fromkeys(dp))
  req([e["path"]for e in r["data"]]==dp,"exact original-freezer data closure")
  for e in r["modules"]+r["data"]:
   check(virtual(e["path"]),e);audited_sources.add(e["path"])
  for key in ("pins","original_inputs","compact14_inputs"):req(r[key]==plan[key],"request runtime/dependency pin")
  receipts.append({"role":role,"request":bind(raw),"modules":len(r["modules"]),"named_theorems":len(r["theorems"]),"guard_theorems":len(r["contract"]["theorems"]),"mode":r["spec"]["mode"]})
 req(len(receipts)==25,"25 frozen roles")
 req({p.name for p in a.requests.glob("*.json")}=={r["role"]+".json"for r in receipts},"no extra request JSON")
 pins=decode(control(PREFIX+"/harness/pins.json"))
 report={"session_id":"sess-20261214-0605-46fb","kind":"INDEPENDENT_ACTUAL_FROZEN_D2_PLAN_REVIEW","status":"complete_source_bound_24_shard_plan_and_25_requests_pass",
 "plan":bind(planraw),"control_sources_commit":a.control_commit,"base_commit":BASE,"source_commit":SOURCE,"source_tree":TREE,
 "materializer_sha256":PINS["materialize.py"],"planner_sha256":PINS["build_plan.py"],"archive":bind(archive),"manifest":bind(manifestraw),
 "all_frozen_requests":receipts,"shards":24,"leaves":1272,"branches":1271,"groups":40,"each_shard_leaves":53,
 "exact_original_source_files_rehashed":len(virtual_cache),"distinct_source_and_data_paths_rehashed":len(audited_sources),
 "common_modules":14,"final_imported_modules":1286,"final_new_modules":43,"final_compile_kernel_pairs":44,
 "original_donor_and_rows_literal_contract":True,"root_seed_empty":True,"runtime_pins":pins,
 "only_read_only_git_operations":True,"Lean_execution_performed":False,"full_D2_donor_proved":False,"registered_stock_verdict":None,
 "reviewer_sha256":sha256(Path(__file__).read_bytes()).hexdigest(),"elapsed_seconds":time.perf_counter()-start}
 req(not a.output.exists(),"new report only");a.output.write_text(json.dumps(report,sort_keys=True,indent=2)+"\n")
 print(json.dumps({k:v for k,v in report.items()if k not in ("all_frozen_requests","runtime_pins")},sort_keys=True))
if __name__=="__main__":main()

