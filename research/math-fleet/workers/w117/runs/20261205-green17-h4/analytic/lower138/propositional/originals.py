"""Bind each required signed original clause to checked progression or counting semantics."""
from pathlib import Path
import argparse,json
p=argparse.ArgumentParser();p.add_argument("source",type=Path);args=p.parse_args();dst=args.source
orig=json.loads((dst/"initial-map.json").read_text());refs=[]
for d in range(1,138):
    for a in range(138-2*d):refs.append(f"redClause {a} {d} (by decide) (by decide)")
for d in range(1,138):
    for a in range(138-16*d):refs.append(f"blueClause {a} {d} (by decide) (by decide)")
for i in range(139):
    refs.append(f"zeroClause {i}")
    for k in range(11):
        if i<k+1:refs.append(f"rangeClause {i} {k+1} (by decide) (by decide)")
        refs.append(f"monotoneClause {i} {k} (by decide)")
for i in range(138):
    for k in range(11):
        for j in range(4):refs.append(f"((changes {i} ⟨{k},by decide⟩)[{j}]?.getD (zeroClause 0))")
refs.append("capClause")
for length,bound in ((17,1),(34,2),(51,3),(68,4),(73,5),(85,6),(102,8)):
    for s in range(138-length+1):
        for k in range(11):refs.append(f"regionClause {s} {length} {bound} {k} (by decide) (by decide) (by decide)")
assert len(refs)==19000
from collections import defaultdict
groups=defaultdict(list)
for h,(_,cluster) in orig.items():groups[cluster].append(int(h))
assert sum(map(len,groups.values()))==4257
for num,gs in sorted(groups.items()):
    suffix=f"{num:03}"
    text=["import Changes138",f"import BoolInput{suffix}","","namespace Green17Prefix138","open Green17BoolProof","set_option maxHeartbeats 0","set_option maxRecDepth 100000",""]
    for h in gs:text.append(f"private def source{h} : CheckedClause := "+refs[h-1])
    text+=["",f"theorem from_original{suffix} (f : Nat → Bool) (m : LocalModel f) : Input{suffix} (assignment f) where"]
    for h in gs:text.append(f"  i{h} := blocked_of_eval (assignment f) source{h}.clause (source{h}.sound f m)")
    text+=[f"#print axioms from_original{suffix}","end Green17Prefix138",""]
    (dst/f"Orig138_{suffix}.lean").write_text("\n".join(text))
allrows=["import BoolInputModel"]+[f"import Orig138_{j:03}" for j in groups]+["","namespace Green17Prefix138","open Green17BoolProof","","theorem original_inputs (f : Nat → Bool) (m : LocalModel f) : InputModel (assignment f) where"]+[f"  group{j} := from_original{j:03} f m" for j in groups]+["#print axioms original_inputs","end Green17Prefix138",""]
(dst/"OriginalInputs138.lean").write_text("\n".join(allrows))
print("Typed source locations",len(refs),"indices checked",len(orig),"physical groups",len(groups))
