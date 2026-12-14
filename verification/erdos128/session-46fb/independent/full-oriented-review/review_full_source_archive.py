#!/usr/bin/env python3
"""Independent byte, full-tree interface, and partition review of D2 source archive.
This review executes no Lean or generated source and writes no Git objects/refs.
The exact arithmetic acceptance remains in the separately replayed full packet.
"""
from pathlib import Path,PurePosixPath
from hashlib import sha256,sha1
from fractions import Fraction as F
import argparse,ast,importlib.util,json,re,tarfile,time
ARCHIVE_SHA="17f9171dd2bddccfb12dc7cd6ad219ac5a55dea2d1e171a0344a4c93a8c1238c"
MANIFEST_SHA="87a1f6fe6b2a876308d0b38d1042f9e3af7092e473e59eacb41814afbfa40780"
PACKET_SHA="ca9e3d85f17b712eb56b81abf87957a4c91475f86789dcc8daba40faa1f3826b"
RESULT_SHA="3fb7d57767234a5566933474c4c1aacdb89ebdbfad05e29875d42d102e1eeed3"
PREFIX="verification/erdos128/session-46fb/shards/full-d2"
NS="E128Session46fb.D2Full"
SEED=NS+"Common.seedSystem"
GRAPH="E128Session46fb.D2Domain.graph"
BINDING="6858a261082cba00d4f29b0a8c3205a3b5031bdc8e314681623e9c2b625df944"

def req(x,msg):
 if not x:raise ValueError(msg)
def sha(b):return sha256(b).hexdigest()
def blob(b):return sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()
def pair(items):
 d={}
 for k,v in items:
  req(k not in d,"duplicate JSON key");d[k]=v
 return d
def bad(x):raise ValueError("nonfinite JSON")
def decode(b):return json.loads(b,object_pairs_hook=pair,parse_constant=bad)
def compact(s):return " ".join(s.split())
def bind(b):return {"bytes":len(b),"sha256":sha(b),"git_blob":blob(b)}
def modulepath(s):return "lemmas/"+s.replace(".","/")+".lean"
def tab(a):return "tab ["+", ".join(map(str,a))+"]"
def system(path):
 s=SEED
 for a,b in path:
  req(len(a)==14 and all(type(x)is int for x in a),"path normal")
  q=F(b);req(q in (F(1,2),F(-1,2)),"path threshold")
  if q>0:
   req(set(a)<={0,1}and any(a),"positive path row")
   s="("+s+".append ("+tab(a)+") 20)"
  else:
   req(set(a)<={0,-1}and any(a),"negative path row")
   s="("+s+".append (fun i => -(("+tab([-x for x in a])+") i)) (-20))"
 return s
def theorem_blocks(source):
 return [(int(m[1]),m[0]) for m in re.finditer(r"^theorem node([0-9]{5})[\s\S]*?(?=^theorem node|^end E128Session46fb[.]D2FullGroup)",source,re.M)]

def main():
 cli=argparse.ArgumentParser(description=__doc__)
 for n in ("archive","manifest","original-contracts","output"):cli.add_argument("--"+n,type=Path,required=True)
 a=cli.parse_args();start=time.perf_counter()
 raw=a.archive.read_bytes();req(sha(raw)==ARCHIVE_SHA,"exact archive SHA")
 mr=a.manifest.read_bytes();req(sha(mr)==MANIFEST_SHA,"exact manifest SHA");m=decode(mr)
 req(m["scope"]=="full_d2_core"and m["seed_path"]==[]and m["domain_binding"]==BINDING,"full empty seed scope")
 req((m["leaf_count"],m["branch_count"],m["group_count"])==(1272,1271,40),"exact tree counts")
 req(m["Lean_acceptance"]is False and m["full_D2_donor_proved"]is False,"candidate scope")
 req({k:m["archive"][k]for k in ("bytes","sha256","git_blob")}==bind(raw),"archive manifest binding")
 inventory={};kinds={}
 for x in m["files"]:
  name=x["path"];parts=name.split("/")
  req(not PurePosixPath(name).is_absolute()and all(z not in ("",".","..")for z in parts)and "\\"not in name and ":"not in name,"safe member path")
  req(name not in inventory,"duplicate manifest file")
  match=re.fullmatch(r"lemmas/E128Session46fb/D2Full(Common|Root|Result|Leaf([0-9]{4})|Group([0-9]{4}))[.]lean",name)
  if match:
   kind=("leaf"if match[2]else"group"if match[3]else match[1].lower())
   req(x["kind"]==kind and x["module"]==NS+match[1],"module manifest identity")
   req(0<x["bytes"]<=524288,"bounded Lean source")
   if match[2]:req(x["leaf_id"]==int(match[2]),"leaf index")
   if match[3]:req(x["group_id"]==int(match[3]),"group index")
   kinds[name]=kind
  else:
   req(name.startswith(PREFIX+"/"),"owned data/control prefix")
   req(re.fullmatch(re.escape(PREFIX)+r"/(?:specs/(?:s[0-2][0-9]|assembly)[.]json|contracts/(?:s[0-2][0-9]|assembly)[.]lean|generated/[a-z-]+[.]json)",name),"exact control/data whitelist")
   kinds[name]="control"if"/generated/"not in name else"data"
   req(0<x["bytes"]<=16*1024*1024,"bounded data")
  inventory[name]=x
 req(len(inventory)==1371 and sum(x["bytes"]for x in inventory.values())<128*1024*1024,"inventory budget")
 contents={}
 with tarfile.open(a.archive,"r:gz")as tf:
  for member in tf:
   req(member.name in inventory and member.name not in contents,"extra/duplicate archive member")
   req(member.isfile()and not member.pax_headers and not member.sparse,"regular canonical tar member")
   req(member.mode==0o644 and member.uid==member.gid==member.mtime==0 and not member.uname and not member.gname,"deterministic tar metadata")
   b=tf.extractfile(member).read();expected=inventory[member.name]
   req(member.size==len(b)==expected["bytes"]and bind(b)=={k:expected[k]for k in ("bytes","sha256","git_blob")},"actual source member binding")
   contents[member.name]=b
 req(set(contents)==set(inventory),"complete archive inventory")
 packet=decode(contents[PREFIX+"/generated/complete-packet.json"])
 req(sha(contents[PREFIX+"/generated/complete-packet.json"])==PACKET_SHA and packet["binding"]==BINDING,"bound complete packet")
 meta=decode(contents[PREFIX+"/generated/leaf-metadata.json"]);req(len(meta)==1272,"metadata leaf coverage")
 generation=decode(contents[PREFIX+"/generated/generation-receipt.json"])
 req(generation["seed_path"]==[]and generation["seed_steps"]==[]and generation["complete_packet_sha256"]==PACKET_SHA,"generation packet/empty root")
 req(generation["generated_modules_Lean_checked"]is False and generation["full_D2_donor_proved"]is False,"generation candidate scope")
 common=contents[modulepath(NS+"Common")].decode();root=contents[modulepath(NS+"Root")].decode()
 req("def seedSystem : LinearSystem 23 := E128Session46fb.D2Domain.baseSystem" in common,"exact unconditioned base system")
 req(sha(contents[modulepath(NS+"Result")])==RESULT_SHA,"unchanged independently supplied result wrapper")
 adjpart=common.split("def emittedAdj : IMat := ",1)[1].split("\n\n",1)[0]
 actualadj=[ast.literal_eval(z)for z in re.findall(r"tab (\[[^\[\]]*\])",adjpart)]
 labels=packet["domain"]["vertices"];expectedadj=[[int([min(labels[i],labels[j]),max(labels[i],labels[j])]in packet["domain"]["edges"])for j in range(14)]for i in range(14)]
 req(actualadj==expectedadj,"literal original D2 adjacency")
 groupblocks={}
 for g in range(40):
  name=modulepath(NS+f"Group{g:04d}");text=contents[name].decode()
  blocks=theorem_blocks(text)
  req([i for i,_ in blocks]==list(range(g*32,min((g+1)*32,1271))),"exact group branch identities")
  groupblocks.update(dict(blocks))
 leaves=[];branches=[]
 def walk(node,path):
  if node[0]=="q":
   i=len(leaves);leaves.append((node,path))
   r=meta[i];req(r["leaf_id"]==i and r["module"]==NS+f"Leaf{i:04d}"and r["path"]==modulepath(r["module"]),"leaf metadata identity")
   req(decode(r["signed_path"])==path and r["depth"]==len(path)and r["rows"]==23+len(path),"full leaf signed path")
   b=contents[r["path"]];req(r["source_sha256"]==sha(b)and r["source_git_blob"]==blob(b)and r["source_bytes"]==len(b),"metadata source binding")
   req((r["products"],r["halves"],r["squares"])==tuple(len(x)for x in node[1]),"raw leaf term count binding")
   text=b.decode();decl=re.search(r"def system : LinearSystem [0-9]+ := ([^\n]+)",text)
   req(decl and compact(decl[0])==compact(f"def system : LinearSystem {23+len(path)} := "+system(path)),"actual leaf system/full path")
   sound="theorem sound : ∀ w : W, (∀ i, 0 ≤ w i) → system.Holds w → Good "+GRAPH+" w := leaf_sound system "+GRAPH+" certificate checked"
   tail=text[text.index("theorem sound :"):text.index("\nend ",text.index("theorem sound :"))]
   req(compact(tail)==compact(sound),"actual leaf sound theorem has exact premises")
   return NS+f"Leaf{i:04d}.sound"
  req(node[0]=="b"and len(node)==5 and node[2]=="1/2"and set(node[1])=={0,1},"branch schema")
  pos=[node[1],"1/2"];neg=[[-x for x in node[1]],"-1/2"]
  left=walk(node[3],path+[pos]);right=walk(node[4],path+[neg]);i=len(branches);branches.append((path,left,right))
  s=system(path)
  expected=f"theorem node{i:05d} : ∀ w : W, (∀ i, 0 ≤ w i) → {s}.Holds w → Good {GRAPH} w := E128Session46fb.D2Assemble.split_sound {s} ({tab(node[1])}) 20 {GRAPH} {left} {right}"
  req(compact(groupblocks[i])==compact(expected),"actual branch signed system/children "+str(i))
  return NS+f"Group{i//32:04d}.node{i:05d}"
 final=walk(packet["tree"],[])
 req((len(leaves),len(branches),final)==(1272,1271,NS+"Group0039.node01270"),"full source tree root")
 expectedroot="theorem core : ∀ w : W, (∀ i, 0 ≤ w i) → "+SEED+".Holds w → Good "+GRAPH+" w := "+final
 core=root[root.index("theorem core :"):root.index("\nend ",root.index("theorem core :"))]
 req(compact(core)==compact(expectedroot),"exact empty-root core theorem")
 expectedmods=[NS+"Common"]+[NS+f"Leaf{i:04d}"for i in range(1272)]+[NS+f"Group{i:04d}"for i in range(40)]+[NS+"Root",NS+"Result"]
 req([x["module"]for x in m["ordered_modules"]]==expectedmods,"full generated module order")
 req({x["module"]for x in inventory.values()if"module"in x}==set(expectedmods),"complete generated modules")
 shards=m["shards"];req([s["id"]for s in shards]==[f"s{i:02d}"for i in range(24)],"exact 24 shard IDs")
 req(sorted(i for s in shards for i in s["leaf_ids"])==list(range(1272))and all(len(s["leaf_ids"])==53 and s["leaf_ids"]==sorted(set(s["leaf_ids"]))for s in shards),"disjoint 24x53 leaf partition")
 own=m["common_modules"]
 for shard in shards:
  role=shard["id"];ids=shard["leaf_ids"];spec=decode(contents[shard["spec_path"]]);guard=contents[shard["contract_path"]].decode()
  mods=[{"module":NS+f"Leaf{i:04d}","path":modulepath(NS+f"Leaf{i:04d}")}for i in ids]
  req(spec["mode"]=="support_lemma"and spec["modules"]==own+mods,"shard ordered source closure")
  names=[f"E128Expected46fb.full_d2_cell{i:04d}_type"for i in ids]
  req(spec["contract_theorems"]==shard["contract_theorems"]==names,"shard guard name coverage")
  req(re.findall(r"^theorem (full_d2_cell[0-9]{4}_type)",guard,re.M)==[n.split(".")[-1]for n in names],"actual shard guard theorem coverage")
 assembly=decode(contents[m["assembly_spec_path"]])
 req(assembly["mode"]=="full_d2_endpoint"and assembly["donor_theorem"]==NS+"Result.donor"and assembly["transfer_theorem"]==NS+"Result.rows"and assembly["transfer_selector"]=="explicit_rows","exact final donor/rows selector")
 modules=own+[{"module":n,"path":modulepath(n)}for n in expectedmods[1:-1]]+[{"module":"E128Session46fb.TwoRows","path":"lemmas/E128Session46fb/TwoRows.lean"},{"module":NS+"Result","path":modulepath(NS+"Result")}]
 req(assembly["modules"]==modules,"full ordered assembly source closure")
 spec=importlib.util.spec_from_file_location("original_full_d2_contracts",a.original_contracts);contracts=importlib.util.module_from_spec(spec);spec.loader.exec_module(contracts)
 guard,names=contracts.endpoint_contract(assembly["contract_imports"],assembly["donor_theorem"],assembly["transfer_theorem"],assembly["transfer_selector"])
 req(guard.encode()==contents[m["assembly_contract_path"]]and names==assembly["contract_theorems"]==m["assembly_contract_theorems"],"actual independent original endpoint contract bytes")
 report={"session_id":"sess-20261214-0605-46fb","kind":"INDEPENDENT_D2_FULL_SOURCE_ARCHIVE_REVIEW","status":"source_inventory_and_full_tree_interfaces_pass","archive":bind(raw),"manifest":bind(mr),
 "reviewer_sha256":sha(Path(__file__).read_bytes()),"endpoint_contract_builder_sha256":sha(a.original_contracts.read_bytes()),"all_member_hashes_checked":1371,"expanded_source_bytes":sum(len(b)for b in contents.values()),
 "generated_modules":1315,"q_leaves":1272,"branches":1271,"groups":40,"shards":24,"leaves_per_shard":[53]*24,
 "all_leaf_systems_equal_full_signed_paths":True,"all_branch_systems_and_children_equal_complete_packet":True,
 "root_seed_empty":True,"root_system_definitionally_original_baseSystem":True,"literal_adjacency_matches_complete_D2_packet":True,
 "exact_result_wrapper_sha256":RESULT_SHA,"final_original_donor_and_rows_contract_byte_equal":True,
 "complete_packet_sha256":PACKET_SHA,"Lean_execution_performed":False,"full_D2_donor_proved":False,"registered_stock_verdict":None,
 "elapsed_seconds":time.perf_counter()-start}
 req(not a.output.exists(),"new receipt only");a.output.parent.mkdir(parents=True,exist_ok=True);a.output.write_text(json.dumps(report,sort_keys=True,indent=2)+"\n")
 print(json.dumps(report,sort_keys=True))
if __name__=="__main__":main()

