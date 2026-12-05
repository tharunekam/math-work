"""Fuse an initial segment of the checked geometric and Boolean generators to test the entire derivation without extra premises."""
from pathlib import Path
import argparse,json,re,shutil
p=argparse.ArgumentParser()
p.add_argument("full",type=Path);p.add_argument("proof",type=Path);p.add_argument("out",type=Path);p.add_argument("--pages",type=int,default=1)
args=p.parse_args();src=args.full;dst=args.out;dst.mkdir(parents=True,exist_ok=True)
spec=json.loads((src/"manifest.json").read_text());pages=spec["pages"][:args.pages];total=sum(j["steps"] for j in pages)
rows=[];initial=set();refs=set()
with args.proof.open() as proof:
    for line in proof:
        if len(rows)==total:break
        xs=list(map(int,line.split()));g=xs[0];hs=list(dict.fromkeys(xs[xs.index(0,1)+1:-1]))
        rows.append((g,hs));refs.add(g);refs.update(hs);initial.update(h for h in hs if h<=spec["base"])
assert len(rows)==total
decl=[]
for k in sorted({g//512 for g in refs}):
    for line in (src/f"BoolClauses{k:03}.lean").read_text().splitlines():
        hit=re.match(r"def C(\d+) ",line)
        if hit and int(hit[1]) in refs:decl.append(line)
assert len(decl)==len(refs)
(dst/"PrefixDefs138.lean").write_text("\n".join(["import Init","namespace Green17BoolProof"]+decl+["end Green17BoolProof",""]))
shutil.copyfile(src/"BoolElimBase.lean",dst/"BoolElimBase.lean")
for pg in pages:
    data=(src/(pg["module"]+".lean")).read_text()
    data=re.sub(r"(?:import BoolClauses\d+\n)+","import PrefixDefs138\n",data)
    (dst/(pg["module"]+".lean")).write_text(data)
orig=[]
for file in sorted(src.glob("Orig138_*.lean")):
    for line in file.read_text().splitlines():
        hit=re.match(r"private def source(\d+) :",line)
        if hit and int(hit[1]) in initial:orig.append(line)
assert len(orig)==len(initial)
body=["import Changes138"]+["import "+pg["module"] for pg in pages]+["","namespace Green17Prefix138.PrefixProof","open Green17BoolProof","set_option maxHeartbeats 0","set_option maxRecDepth 100000",""]+orig+[""]
for h in sorted(initial):body.extend([f"theorem base{h} (f : Nat → Bool) (m : LocalModel f) : C{h} (assignment f) :=",f"  blocked_of_eval (assignment f) source{h}.clause (source{h}.sound f m)"])
for g,hs in rows:body.extend([f"theorem raw{g} (f : Nat → Bool) (m : LocalModel f) : C{g} (assignment f) :=",
    f"  step{g} (assignment f)"+"".join(f" ({'base' if h in initial else 'raw'}{h} f m)" for h in hs)])
body.extend([f"#print axioms raw{rows[-1][0]}","end Green17Prefix138.PrefixProof",""])
(dst/"PrefixFromGeometry.lean").write_text("\n".join(body))
summary={"steps":total,"positive_hints":sum(x["hints"] for x in pages),"original_clauses":len(initial),"first":rows[0][0],"last":rows[-1][0],"strict_original_model":"Green17Prefix138.LocalModel"}
(dst/"prefix-selection.json").write_text(json.dumps(summary,indent=2)+"\n")
print(summary,flush=True)
