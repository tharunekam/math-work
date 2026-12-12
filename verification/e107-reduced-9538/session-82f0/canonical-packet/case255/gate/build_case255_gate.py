#!/usr/bin/env python3
"""Reproduce only the reviewed four-stage Case255 gate draft. No Lean, Git, or activation."""
from pathlib import Path
import ast,copy,difflib,hashlib,json

GATE=Path(__file__).resolve().parent
REPO=GATE.parents[5]
SESSION="sess-20261211-2255-82f0"
CLAIM="93bae7564d89d4fcd2f2977207dbe070b4e219d4"
BASE_WORKER="6e714464e24b10cc610fdd752cf16570c902bac6"
PREFIX="verification/e107-reduced-9538/session-82f0/canonical-packet/case255"
LIVE=".github/workflows/e107-packet-case255-82f0.yml"
PINS={
 "check.py":"3351f5ba51b6b7b2e8c971f8f57578eafc78c96c2b10a51362ea026a34911747",
 "request.json":"473671400b87820154750531678bc2e333a513cd5df1ebf9167b561ddec4f9e7",
 "e107-canonical-82f0.yml":"9d25854dd756b4c6aeb7b5c29bbe9aadd9784af45fab3bd257967a28eb992295",
 "case255-original-source-bindings.json":"f4626a052445f93aeb63dcb494b53da3c275d11ff9e3d9544d5a853e82fefee8"}
SOURCE_SHAS={
 "quadrant":"4c340ec18eed26433b2c1cfd0bc637bac828cf9c5afe58f1b67f888e01236f47",
 "intermediate":"c08e061807db83911cc7b5e4e28be4c17ebe4cb711139fa395bd74e3aa1d197e",
 "leaf":"4f1b2a558bcef73bea8f8cc6dfc2b4d72c3d5dcecbfeb0152f7c831674df879f"}
SCOPE=("Exact Case255 genuine canonical four-stage chain: root range reduction, "
       "[0,256) quadrant reduction, [163,256) intermediate reduction, and the "
       "[255,256) leaf. Only case255 is closed; the other ancestor premises remain "
       "explicit. This is not the complete52-file/990-case packet or full problem.")

def fp(b):
 return {"bytes":len(b),"git_blob":hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest(),
         "sha256":hashlib.sha256(b).hexdigest()}
def rel(p):return p.relative_to(REPO).as_posix()
def enc(d):return (json.dumps(d,indent=2,ensure_ascii=False)+"\n").encode()
def put(n,b):(GATE/n).write_bytes(b)
def replacements(b,rows):
 records=[]
 for label,old,new,count in rows:
  old=old.encode();new=new.encode()
  assert b.count(old)==count,(label,b.count(old),count)
  records.append({"label":label,"old":old.decode(),"new":new.decode(),"occurrences":count})
  b=b.replace(old,new)
 return b,records
def inverse(b,rows):
 for _,old,new,_ in reversed(rows):b=b.replace(new.encode(),old.encode())
 return b
def changed(a,b,path=""):
 if isinstance(a,dict)and isinstance(b,dict):
  out=[]
  for k in a:
   if k not in b:out.append({"path":path+"/"+k,"removed":a[k]})
   else:out.extend(changed(a[k],b[k],path+"/"+k))
  for k in b:
   if k not in a:out.append({"path":path+"/"+k,"added":b[k]})
  return out
 if isinstance(a,list)and isinstance(b,list)and len(a)==len(b):
  return [r for i,(x,y)in enumerate(zip(a,b))for r in changed(x,y,path+"/"+str(i))]
 return [] if a==b else [{"path":path,"old":a,"new":b}]
def nested_helpers(text):
 tree=ast.parse(text);return {n.name:ast.get_source_segment(text,n)
  for n in ast.walk(tree)if isinstance(n,(ast.FunctionDef,ast.AsyncFunctionDef))and n.name!="main"}

def main():
 base={n:(GATE/"baseline"/n).read_bytes()for n in PINS}
 for n,b in base.items():assert fp(b)["sha256"]==PINS[n]
 old=json.loads(base["request.json"]);assert enc(old)==base["request.json"]
 source_records=json.loads(base["case255-original-source-bindings.json"])
 originals={r["id"]:r for r in source_records["descendants"]}
 driver_changes=[
 ("description","Check the genuine E107 root -> child -> leaf interface with unchanged stock tools.",
  "Check the genuine E107 root -> quadrant -> intermediate -> case255 leaf with unchanged stock tools.",1),
 ("source-stage documentation","The three local prerequisites are introduced sequentially.",
  "The four source stages are introduced sequentially.",1),
 ("receipt scope schema","e107-canonical-stock-native-receipt-v1","e107-case255-stock-native-receipt-v1",1),
 ("request scope schema","e107-canonical-stock-native-v1","e107-case255-stock-native-v1",1),
 ("exact stage order",'["root", "child", "leaf"]','["root", "quadrant", "intermediate", "leaf"]',2),
 ("exact source kinds",'["reduction", "reduction", "step"]','["reduction", "reduction", "reduction", "step"]',1),
 ("kind diagnostic","Wrong root/child/leaf kinds","Wrong root/quadrant/intermediate/leaf kinds",1),
 ("axiom inventory",'len(audit["axiom_names"]) == 7','len(audit["axiom_names"]) == 8',1),
 ("distinct axiom inventory",'len(set(audit["axiom_names"])) == 7','len(set(audit["axiom_names"])) == 8',1),
 ("exact public type inventory",'len(audit["examples"]) == 3','len(audit["examples"]) == 4',1),
 ("last stage is the leaf",'stages[2]["module"]','stages[3]["module"]',2),
 ("audit module documentation","Exact canonical root, real child, and sample-21 leaf contracts.",
  "Exact canonical root, quadrant, intermediate, and case255 leaf contracts.",1),
 ("native compiler/kernel inventory",'len(summary["native"]) == 4','len(summary["native"]) == 5',1),
 ("bounded result description",
  "Exact root reduction, real child reduction and sample-21 leaf accepted locally by unchanged stock checker and separate strict compiler/kernel gates",
  "Exact Case255 root/quadrant/intermediate reductions and singleton leaf accepted locally by unchanged stock checker and separate strict compiler/kernel gates; other range premises remain explicit",1),
 ("reported accepted inventory",'"native_modules": 4, "public_axiom_reports": 7',
  '"native_modules": 5, "public_axiom_reports": 8',1),
 ]
 driver,driver_diff=replacements(base["check.py"],driver_changes)
 assert inverse(driver,driver_changes)==base["check.py"]
 ast.parse(driver.decode())
 helpers_old=nested_helpers(base["check.py"].decode())
 helpers_new=nested_helpers(driver.decode())
 assert helpers_old==helpers_new
 old_source_paths=(
 "      - 'lemmas/E107Session82f0/Prototype/Root.lean'\n"
 "      - 'lemmas/E107Session82f0/Prototype/Child.lean'\n"
 "      - 'lemmas/E107Session82f0/Prototype/Leaf.lean'")
 new_source_paths=(
 "      - 'lemmas/E107Session82f0/Prototype/Root.lean'\n"
 "      - 'lemmas/E107Session82f0/PacketSmoke/Case255/Quadrant.lean'\n"
 "      - 'lemmas/E107Session82f0/PacketSmoke/Case255/Intermediate.lean'\n"
 "      - 'lemmas/E107Session82f0/PacketSmoke/Case255/Leaf.lean'")
 workflow_changes=[
 ("workflow title","E107 genuine canonical interface and real child 82f0",
  "E107 Case255 genuine canonical four-stage chain 82f0",1),
 ("owned gate directory","verification/e107-reduced-9538/session-82f0/canonical-interface/gate",
  PREFIX+"/gate",5),
 ("workflow/artifact/swap scope name","e107-canonical-82f0","e107-packet-case255-82f0",9),
 ("actual source trigger paths",old_source_paths,new_source_paths,1),
 ("exact sparse source closure","            /lemmas/E107Session82f0/Prototype/",
  "            /lemmas/E107Session82f0/Prototype/Root.lean\n            /lemmas/E107Session82f0/PacketSmoke/Case255/",1),
 ("actual job name","name: canonical-stock-and-native","name: case255-stock-and-native",1),
 ("verification step description","Check real root child and leaf with both gates",
  "Check the exact Case255 chain with both gates",1),
 ]
 workflow,workflow_diff=replacements(base["e107-canonical-82f0.yml"],workflow_changes)
 assert inverse(workflow,workflow_changes)==base["e107-canonical-82f0.yml"]
 assert not (REPO/LIVE).exists(),"Live workflow must remain absent during draft construction"
 request=copy.deepcopy(old)
 request.update(schema="e107-case255-stock-native-v1",claim_commit=CLAIM,scope=SCOPE,workflow_path=LIVE)
 root=copy.deepcopy(old["stages"][0])
 root_bytes=(REPO/root["source_path"]).read_bytes()
 assert fp(root_bytes)=={k:root[k]for k in ("bytes","git_blob","sha256")}
 assert root["sha256"]=="e75848b7f627a9191da6bddb32df06ed577527ff3f27bee609d4b94183befb08"
 stages=[root];bound=[]
 for ident,old_id,title in [
  ("quadrant","reduction00","Quadrant"),("intermediate","reduction02","Intermediate"),("leaf","leaf05","Leaf")]:
  row=originals[old_id];path="lemmas/E107Session82f0/PacketSmoke/Case255/"+title+".lean"
  b=(REPO/path).read_bytes();pin=fp(b)
  assert pin["sha256"]==SOURCE_SHAS[ident]and b.count(b"/-!")==1
  restored=b.replace(b"/-!",b"/-",1)
  assert fp(restored)=={k:row[k]for k in ("bytes","git_blob","sha256")}
  module=row["module"]if row["kind"]=="reduction"else"E107Case255Leaf82f0"
  expected={"type":"reduction"if row["kind"]=="reduction"else"step",
    "problem":row["path"].split("/",1)[1][:-5],"theorem":row["theorem"],
    "imports":row["imports"][0],"target":row["target"],"verdict":"accepted",
    "reason":"kernel accepted; axioms within propext, Classical.choice, Quot.sound"}
  if row["kind"]=="reduction":expected["module"]=module
  stages.append({"id":ident,"path":row["path"],"source_path":path,**pin,"module":module,
    "imports":row["imports"],"hypothesis_count":row["hypothesis_count"],"expected":expected})
  bound.append({"id":ident,"original_id":old_id,"original_source_path":row["source_path"],
    "original":fp(restored),"source_path":path,"actual":pin,
    "inserted_byte":"!","inserted_byte_offset":b.index(b"/-!")+2,
    "exact_original_recovered_by_marker_inverse":True})
 request["stages"]=stages
 examples=[copy.deepcopy(old["audit"]["examples"][0])]
 for row in stages[1:]:
  namespace=row["module"].replace("OMAReductions.","OMA.",1)
  premises=[namespace+".H"+str(i)for i in range(1,row["hypothesis_count"]+1)]
  examples.append({"type":" → ".join(premises+[row["expected"]["target"]]),
   "term":row["expected"]["theorem"]})
 audit_names=old["audit"]["axiom_names"][:5]+[r["expected"]["theorem"]for r in stages[1:]]
 assert len(audit_names)==len(set(audit_names))==8
 request["audit"]={"module":"E107Case255Audit82f0","examples":examples,"axiom_names":audit_names}
 request["provenance"]["case255_chain"]={
  "session":SESSION,"claim_commit":CLAIM,
  "prototype_worker":BASE_WORKER,"prototype_run":48938750033,
  "prototype_gates_must_be_authenticated_before_activation":True,
  "prototype_acceptance":{"status":"AUTHENTICATED_PASS",
   "audit_sha256":"7e504b04b396b9bbd3531932cb7ef30bac3c10589d2f04cf5630dff0c0a2d477",
   "stock_checks":3,"strict_compiler_fresh_kernel_pairs":4,
   "public_type_examples":3,"ordered_axiom_reports":7,"audit_assertions":1855},
  "root_source_read_only":True,
  "full_packet_source_snapshot":"b6e1c930043bbd5dbd883a7db46735e5ce6b2135",
  "full_packet_original_owner":"sess-20261211-2304-n2xr",
  "original_source_binding_sha256":PINS["case255-original-source-bindings.json"],
  "source_change":"Only the three descendant leading credit-block markers gain !; root and every mathematical/source-credit byte otherwise remain unchanged.",
  "closed_case_interval":[255,256],"complete_990_scope_claimed":False,
  "registered_H2_proved":False,"publication_scope_claimed":False}
 for key in ["enabled","session","upstream","runtime","canonical","execution"]:
  assert request[key]==old[key]
 assert request["stages"][0]==old["stages"][0]
 assert [r["id"]for r in stages]==["root","quadrant","intermediate","leaf"]
 assert [r["hypothesis_count"]for r in stages]==[4,2,3,0]
 assert [r["expected"]["type"]for r in stages]==["reduction","reduction","reduction","step"]
 assert all(stages[i]["imports"]==[stages[i-1]["module"]]for i in range(1,4))
 assert len(request["canonical"])==6 and len(request["upstream"]["trusted_files"])==98
 for key,value in old["provenance"].items():assert request["provenance"][key]==value
 request_bytes=enc(request)
 put("check.py",driver);put("request.json",request_bytes)
 put("e107-packet-case255-82f0.yml",workflow)
 repair=REPO/PREFIX/"source-repair/repair.json"
 assert fp(repair.read_bytes())["sha256"]=="06525f890bc2da99e68388935b1e8ebf7967478f11cad0d6cc97e9ff69f1bea7"
 helper_bindings=[{"name":n,"sha256":hashlib.sha256(s.encode()).hexdigest()}
  for n,s in sorted(helpers_old.items())]
 report={"session":SESSION,"claim_commit":CLAIM,"status":"INACTIVE_CASE255_GATE_FOR_INDEPENDENT_REVIEW",
  "baseline_worker":BASE_WORKER,"baseline_control_files":[{"path":rel(GATE/"baseline"/n),**fp(b)}for n,b in base.items()],
  "driver":{"path":rel(GATE/"check.py"),**fp(driver),"exact_substitutions":driver_diff,
    "inverse_restores_prototype":True,"python_ast_parsed":True,
    "all_helpers_byte_identical":helper_bindings},
  "workflow":{"draft_path":rel(GATE/"e107-packet-case255-82f0.yml"),"intended_live_path":LIVE,
    **fp(workflow),"exact_substitutions":workflow_diff,"inverse_restores_prototype":True,
    "live_path_absent":True,"pins_permissions_resources_timeouts_and_always_upload_unchanged":True},
  "request":{"path":rel(GATE/"request.json"),**fp(request_bytes),"json_diff":changed(old,request),
    "unchanged_blocks":["enabled","session","upstream","runtime","canonical","execution"],
    "root_stage_byte_bindings_and_contract_unchanged":True,"historical_provenance_preserved":True},
  "source_repair_manifest":{"path":rel(repair),**fp(repair.read_bytes())},
  "descendant_sources":bound,
  "inventory":{"stage_ids":[r["id"]for r in stages],"source_kinds":[r["expected"]["type"]for r in stages],
    "hypothesis_counts":[4,2,3,0],"stock_checks":4,"strict_compiler_fresh_kernel_pairs":5,
    "ordered_axiom_reports":8,"public_type_examples":4,"raw_commands_if_complete":14,
    "canonical_ancestors":6,"trusted_upstream_files":98},
  "linear_ancestor_rule_validated":True,
  "scope":"Only the singleton255 proof closes; root/quadrant/intermediate reductions keep all other explicit premises.",
  "activation_requirements":["Authenticated complete prototype48938750033 PASS",
    "Independent four-stage source/gate/type/cardinality review","Coordinator immutable source/request readback and explicit activation"],
  "prototype_acceptance":request["provenance"]["case255_chain"]["prototype_acceptance"],
  "new_Lean_execution":False,"new_CI_run":None,"all_990_canonical_leaves_proved":False,
  "registered_H2_proved":False,
  "root_problem_proved":False,"publication_performed":False}
 put("adaptation-review.json",enc(report))
 diff=[]
 for oldname,newname,b in [("check.py","check.py",driver),("request.json","request.json",request_bytes),
  ("e107-canonical-82f0.yml","e107-packet-case255-82f0.yml",workflow)]:
  diff.extend(difflib.unified_diff(base[oldname].decode().splitlines(True),b.decode().splitlines(True),
   fromfile="baseline/"+oldname,tofile=newname))
 put("adaptation.patch","".join(diff).encode())
 files=["baseline/"+n for n in PINS]+["check.py","request.json","e107-packet-case255-82f0.yml",
  "adaptation-review.json","adaptation.patch","build_case255_gate.py","README.md"]
 put("staging-manifest.json",enc({"session":SESSION,"claim_commit":CLAIM,
  "status":"INACTIVE_UNCOMPILED_BOUNDED_FOUR_STAGE_GATE",
  "files":[{"path":rel(GATE/n),**fp((GATE/n).read_bytes())}for n in files],
  "bound_root":root,"bound_descendants":bound,
  "live_workflow_included":False,"activation_owner":"/root/lean_runtime"}))
 print(json.dumps({"driver":fp(driver),"request":fp(request_bytes),"workflow":fp(workflow),
  "review":fp((GATE/"adaptation-review.json").read_bytes()),
  "manifest":fp((GATE/"staging-manifest.json").read_bytes()),"file_count":len(files),
  "helpers_preserved":len(helper_bindings),"new_runs":0},indent=2))
if __name__=="__main__":main()

