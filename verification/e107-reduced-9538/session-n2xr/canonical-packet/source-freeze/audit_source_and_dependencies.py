#!/usr/bin/env python3
"""Read-only dependency audit of the existing E107 52-file candidate packet.
This program does not execute Lean, the generator, or a proof checker.
"""
from pathlib import Path
from collections import Counter
from datetime import datetime, timezone
import hashlib, json, re

HERE = Path(__file__).resolve().parent
WORK = HERE.parents[4]
SOURCE = WORK / "lemmas/E107CanonicalPacketN2xr/candidate"
def digest(data):
    return {"bytes":len(data), "sha256":hashlib.sha256(data).hexdigest(),
            "git_blob":hashlib.sha1(b"blob "+str(len(data)).encode()+b"\0"+data).hexdigest()}
def need(ok, why):
    if not ok: raise ValueError(why)
def readback(name):
    v=json.loads((HERE/"readbacks"/(name.replace("/","__")+".json")).read_text())
    data=v["readback"]["content"].encode()
    need(digest(data)["git_blob"]==v["readback"]["sha"],"readback Git identity "+name)
    return data
raw_manifest=(HERE/"original-full-packet-manifest.json").read_bytes()
need(hashlib.sha256(raw_manifest).hexdigest()=="e918804698ee0f23113afeccbf1171647097d1393b00fa038b36c234ba504a17","manifest SHA")
manifest=json.loads(raw_manifest)
owned_manifest=json.loads((HERE/"source-manifest.json").read_text())
files=owned_manifest["files"]
need(len(files)==52 and len({x["path"] for x in files})==52,"exact 52 paths")
root_path=manifest["root"]["path"]
root_stem=root_path.removeprefix("reductions/").removesuffix(".lean")
root_module="OMAReductions.R_"+root_stem.replace(".","_")
root_ns="OMA.R_"+root_stem.replace(".","_")
texts={}
original_by_path={f["path"]:f for f in manifest["files"]+[manifest["root"]]}
for f in files:
    b=(SOURCE/f["path"]).read_bytes()
    need(all(digest(b)[k]==f[k] for k in ("bytes","sha256","git_blob")),"file identity "+f["path"])
    prior=original_by_path[f["path"]]
    need(f["original"]=={k:prior[k] for k in ("bytes","sha256","git_blob")},"original file pin "+f["path"])
    if f["path"]!=root_path:
        need(all(digest(b)[k]==prior[k] for k in ("bytes","sha256","git_blob")),"unchanged descendant "+f["path"])
    texts[f["path"]]=b.decode()
need(sum(x["bytes"] for x in files)==17205192,"total bytes")
need(max(x["bytes"] for x in files)==493034,"maximum bytes")
need(all(x["bytes"]<524288 for x in files),"source cap")
root=texts[root_path]
original=(HERE/"original-root.lean").read_bytes()
need(digest(original)["git_blob"]==manifest["root"]["git_blob"],"original root identity")
repair=(WORK/"lemmas/E107CanonicalN2xr/Root.lean").read_bytes()
old=b"(simp_all [Row.lits, Satisfied, Atom.value]; grind)"
new=b"(simp_all [Row.lits, Satisfied, Atom.value]; all_goals grind)"
need(root.encode()==repair,"owned full root differs from current prototype repair")
need(original.count(old)==1 and repair==original.replace(old,new,1),"sole owned root repair")
prototype_child=(WORK/"lemmas/E107CanonicalN2xr/Child.lean").read_text()
raw_start="/- Exact untrusted reconstruction data"
raw_predicate=prototype_child[prototype_child.index(raw_start):prototype_child.index("\ndef H1 : Prop")]
need(hashlib.sha256(raw_predicate.encode()).hexdigest()==manifest["raw_predicate_sha256"],"prototype raw predicate")
providers={}
obligations={root_ns+".H"+str(i):{"range":list(rng),"provider_parent":root_path}
             for i,rng in enumerate(((0,256),(256,512),(512,768),(768,990)),1)}
modules={root_module:root_path}
for f in manifest["files"]:
    need(f["target"] not in providers,"duplicate target "+f["target"])
    providers[f["target"]]=f
    if f["kind"]=="reduction":
        need(f["module"] not in modules,"duplicate module")
        modules[f["module"]]=f["path"]
reductions=[]
for f in manifest["files"]:
    text=texts[f["path"]]
    imports=re.findall(r"(?m)^import ([A-Za-z0-9_.]+)\s*$",text)
    need(imports==[f["parent_module"]],"actual import "+f["path"])
    need(f["parent_module"] in modules,"unbound generated parent")
    if f["kind"]!="reduction": continue
    need(text[text.index(raw_start):text.index("\ndef H1 : Prop")]==raw_predicate,"RawRefuted exact copy")
    ns=f["module"].replace("OMAReductions.R_","OMA.R_",1)
    hs=[(name,[int(lo),int(hi)]) for name,lo,hi in re.findall(
        r"(?m)^def (H\d+) : Prop := ∀ i : Nat, (\d+) ≤ i → i < (\d+) → RawRefuted i$",text)]
    need(2<=len(hs)<=4,"reducer arity")
    need([h for h,_ in hs]==["H"+str(i+1) for i in range(len(hs))],"consecutive hypothesis labels")
    need(hs[0][1][0]==f["range"][0] and hs[-1][1][1]==f["range"][1],"child outer bounds")
    need(all(a[1][1]==b[1][0] for a,b in zip(hs,hs[1:])),"nonadjacent child intervals")
    need(all(lo<hi for _,(lo,hi) in hs),"empty interval")
    signature=re.search(r"theorem main : (.*?) := by",text,re.S)
    need(signature is not None,"missing main")
    expected=" → ".join([h for h,_ in hs]+[f["target"]])
    need(" ".join(signature.group(1).split())==expected,"exact main type")
    for name,rng in hs:
        key=ns+"."+name
        need(key not in obligations,"duplicate obligation")
        obligations[key]={"range":rng,"provider_parent":f["path"]}
    top=f["parent_module"]==root_module
    need((root_ns+".refuted_iff_raw") in text if top else (root_ns+".refuted_iff_raw") not in text,
         "top/non-top equivalence usage")
    need(".mpr" in text if top else ".mpr" not in text,"reducer equivalence direction")
    reductions.append({"path":f["path"],"range":f["range"],"hypotheses":[{"name":n,"range":rg} for n,rg in hs],
                       "canonical_interface_direction":"mpr" if top else "definitional equality"})
need(set(providers)==set(obligations),"every child obligation must have exactly one provider")
for target,provider in providers.items():
    need(provider["range"]==obligations[target]["range"],"provider interval mismatch")
def depth(path, trail=()):
    need(path not in trail,"import cycle")
    if path==root_path:return 0
    f=next(x for x in manifest["files"] if x["path"]==path)
    return 1+depth(modules[f["parent_module"]],trail+(path,))
levels=Counter(depth(f["path"]) for f in files)
need(dict(levels)=={0:1,1:4,2:11,3:36},"expected 1/4/11/36 tree")
leaf_data={}
total_blocks=total_words=total_chunks=0
case_coverage=[]
for f in manifest["files"]:
    if f["kind"]!="proof":continue
    text=texts[f["path"]]
    lo,hi=f["range"]
    need(re.findall(r"theorem OMA\.solution : ([A-Za-z0-9_.]+) := by",text)==[f["target"]],"exact leaf type")
    chunk_pattern=r"private def table(\d+) : Nat → Nat × Nat := fun j =>\n(.*?)(?=\nprivate def block)"
    tables={}
    for number,body in re.findall(chunk_pattern,text,re.S):
        values=re.findall(r"if j = (\d+) then \((0x[0-9a-f]+), (0x[0-9a-f]+)\) else",body)
        i=int(number)
        need(i not in tables,"duplicate case table")
        need([int(v[0]) for v in values]==list(range(len(values))),"consecutive chunk positions")
        tables[i]=[(int(k),int(a,16),int(b,16)) for k,a,b in values]
        total_chunks+=len(values)
    blocks={}
    for number,blockno,body in re.findall(r"private def block(\d+)_(\d+) : List Nat := \[(.*?)\]",text,re.S):
        i,b=int(number),int(blockno)
        words=re.findall(r"0x[0-9a-f]+",body)
        need(re.sub(r"0x[0-9a-f]+|[\s,]","",body)=="","unexpected trace word syntax")
        need(1<=len(words)<=32,"block bounds")
        need((i,b) not in blocks,"duplicate block")
        blocks[i,b]=[int(w,16) for w in words]
        total_blocks+=1;total_words+=len(words)
    need(sorted(tables)==list(range(lo,hi)),"actual case tables differ from interval")
    starts=[int(x) for x in re.findall(re.escape(root_ns)+r"\.trace_start (\d+) table\d+",text)]
    need(starts==list(range(lo,hi)),"one ordered actual start per case")
    forwards=[int(x) for x in re.findall(re.escape(root_ns)+r"\.refuted_iff_raw (\d+) _ _ \(by rfl\) \(by rfl\)\)\.mp",text)]
    need(forwards==list(range(lo,hi)),"exact forward interface uses")
    extensions=re.findall(r"have t(\d+) := "+re.escape(root_ns)+r"\.trace_extend (\d+) (\d+) table(\d+) block(\d+)_(\d+) t(\d+) \(by decide \+kernel\)",text)
    finals=re.findall(re.escape(root_ns)+r"\.trace_finalize (\d+) (\d+) table(\d+) t(\d+) \(by decide \+kernel\)",text)
    for i in range(lo,hi):
        chunk_ids=sorted(b for j,b in blocks if j==i)
        need(chunk_ids==list(range(len(chunk_ids))),"consecutive blocks")
        ex=[tuple(map(int,x)) for x in extensions if int(x[1])==i]
        need(len(ex)==len(chunk_ids),"one actual extension per block")
        k=9552
        for n,row in enumerate(ex):
            out,j,start,table,block_i,block_n,previous=row
            need((out,j,start,table,block_i,block_n,previous)==(n+1,i,k,i,i,n,n),"actual proof edge mismatch")
            k+=len(blocks[i,n])
        final=[tuple(map(int,x)) for x in finals if int(x[0])==i]
        need(final==[(i,k-1,i,len(chunk_ids))],"actual final empty-clause proof edge")
        provenance=manifest["case_provenance"][i]
        need(provenance["index"]==i and provenance["leaf"]==f["path"],"case provenance destination")
        need(provenance["diagnostic"]["checked_trace_words"]==k-9552,"case word count provenance")
        need(provenance["diagnostic"]["final_empty_id"]==k-1,"case final id provenance")
        case_coverage.append(i)
        leaf_data[i]={"path":f["path"],"blocks":len(chunk_ids),"words":k-9552,
                      "final_id":k-1,"chunks":len(tables[i]),"table":tables[i],
                      "block_words":[blocks[i,n] for n in chunk_ids]}
    if hi-lo>1:
        alternatives=re.search(r"have alternatives : (.*?) := by omega",text,re.S)
        need(alternatives is not None,"missing explicit case split")
        need([int(x) for x in re.findall(r"i = (\d+)",alternatives.group(1))]==list(range(lo,hi)),"case split alternatives")
    else:
        need(f"have eq : i = {lo} := by omega" in text and "subst i" in text,"singleton range proof")
need(sorted(case_coverage)==list(range(990)) and len(case_coverage)==990,"exact once all990 coverage")
need((total_chunks,total_blocks,total_words)==(1648,2603,64335),"whole literal shape counts")
prototype=(WORK/"lemmas/E107CanonicalN2xr/Leaf.lean").read_text()
pt=re.findall(r"if j = (\d+) then \((0x[0-9a-f]+), (0x[0-9a-f]+)\) else",prototype)
pw=re.search(r"private def block21_0 : List Nat := \[(.*?)\]",prototype,re.S)
need([(int(k),int(a,16),int(b,16)) for k,a,b in pt]==leaf_data[21]["table"],"prototype/full case21 table")
need([int(x,16) for x in re.findall(r"0x[0-9a-f]+",pw.group(1))]==leaf_data[21]["block_words"][0],"prototype/full case21 trace")
cases=[{k:v for k,v in leaf_data[i].items() if k not in ("table","block_words")} | {"index":i} for i in range(990)]
packet_source_paths=set(texts)
prototype_child_path="reductions/"+root_stem+".H1.R1.lean"
prototype_leaf_path="proofs/"+root_stem+".H1.R1.H1.lean"
need(prototype_child_path not in packet_source_paths and prototype_leaf_path not in packet_source_paths,"prototype leaked into full packet")
result={"schema":"e107-owned-full-packet-static-source-dependency-audit-v1",
        "session_id":"sess-20261211-2304-n2xr","observed_utc":datetime.now(timezone.utc).isoformat(),
        "status":"PASS_STATIC_OWNED_PACKET_SOURCE_AND_DEPENDENCY_AUDIT",
        "source_snapshot_commit":owned_manifest["source_readback_commit"],
        "source_freeze_claim":owned_manifest["claim_commit"],
        "packet_checkpoint":"073080b22642be453ad734179eb6e23808ef9dd6",
        "manifest":digest(raw_manifest),"files":len(files),"source_bytes":sum(x["bytes"] for x in files),
        "all_file_hashes_and_bytes_authenticated":True,"all_provider_types_and_imports_checked":True,
        "levels":dict(sorted(levels.items())),"reductions":reductions,
        "original_root_identity_authenticated":True,"owned_root_equals_current_prototype_repair":True,"root_only_new_repair_bytes":10,
        "source_freeze_is_owned":True,"remote_ownership_mutated_by_this_auditor":False,
        "prototype_child_and_leaf_are_outside_full_packet":True,
        "prototype_case21_literals_equal_full_packet_case21":True,
        "provided_obligations":len(providers),"covered_indices":[0,990],
        "exact_once_coverage":True,"chunks":total_chunks,"trace_extend_equalities":total_blocks,
        "trace_finalize_equalities":990,"trace_words":total_words,"cases":cases,
        "smallest_leaf":min((f for f in files if f["kind"]=="proof"),key=lambda x:x["bytes"]),
        "case373":next(c for c in cases if c["index"]==373),
        "remaining_gates":["Current original three-file gate must finish and be authenticated.",
          "The source-only claim is bound; full gate review and launch authorization remain separate.",
          "The owned copy contains only the reviewed root repair; preserve all51 exact descendants unless a concrete gate failure requires a separately reviewed fix.",
          "Genuine canonical Lean elaboration and unchanged stock acceptance of every full-packet file.",
          "Strict independent kernel replay and exact-type/standard-axiom audits for every compiled file.",
          "Fresh actual-fork replay and recursive registered-parent publication/acceptance remain separate."],
        "limitations":["This read-only audit executes no Lean, no source generator and no full-packet checker.",
          "Literal trace shapes, graph edges and source identities are checked; Lean computational equalities are not declared proved.",
          "Prior successful Init-only assembly is separate evidence and does not replace canonical stock acceptance.",
          "A root proof, registered H2 solution or upstream publication is not claimed."]}
print(json.dumps(result,indent=2))

