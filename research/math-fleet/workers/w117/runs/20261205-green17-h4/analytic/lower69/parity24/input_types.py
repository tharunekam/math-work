"""Generate the exact original-clause model, keeping learned clause definitions byte-identical to the independent numeric checker."""
import argparse, hashlib, json
from pathlib import Path
from collections import defaultdict
p=argparse.ArgumentParser()
p.add_argument("cnf",type=Path);p.add_argument("proof",type=Path);p.add_argument("out",type=Path)
a=p.parse_args();out=a.out;out.mkdir(parents=True,exist_ok=True)
def sha(path):
    with path.open("rb") as f: return hashlib.file_digest(f,"sha256").hexdigest()
assert sha(a.cnf)=="eaa06374f2e556f63c639234dbff7641cffbc378afeaf65a683eb4c5731641a2"
assert sha(a.proof)=="af3525823399b81167799ec706325bf72aab53c58d3a5453127add05b51678ff"
with a.cnf.open() as f:
    n,base=map(int,next(f).split()[2:]);db={i:tuple(map(int,row.split()[:-1])) for i,row in enumerate(f,1)}
original=set();allused=set();steps=hints=0
with a.proof.open() as f:
    for line in f:
        xs=list(map(int,line.split()));g=xs[0];z=xs.index(0,1)
        hs=xs[z+1:-1];assert xs[-1]==0 and all(0<q<g and q in db for q in hs)
        db[g]=tuple(xs[1:z]);original.update(q for q in hs if q<=base);allused.add(g);allused.update(hs)
        steps+=1;hints+=len(hs)
assert (n,base,steps,hints,len(original),g,db[g])==(1946,34494,141069,6429216,8053,203288,())
def group(g):return "BoolClauses"+str(g//512).zfill(3)
def save(name,lines):(out/(name+".lean")).write_text("\n".join(lines)+"\n")
def decl(g,c):
    expr=" → ".join([f"v {abs(l)-1}={'false' if l>0 else 'true'}" for l in c]+["False"])
    return f"def C{g} (v : Nat → Bool) : Prop := "+expr if c else f"def C{g} (_ : Nat → Bool) : Prop := False"
ds=defaultdict(list)
for g in sorted(allused):ds[group(g)].append(g)
for groupName,gs in ds.items():
    save(groupName,["import Init","namespace Green17BoolProof"]+[decl(g,db[g]) for g in gs]+["end Green17BoolProof"])
ids=sorted(original);clusters=[];owners={}
for start in range(0,len(ids),64):
    subset=ids[start:start+64];ix=start//64;short=f"Input{ix:03}";name="Bool"+short;clusters.append((short,name))
    lines=["import "+z for z in sorted({group(q) for q in subset})]+["","namespace Green17BoolProof",f"structure {short} (v : Nat → Bool) : Prop where"]
    for q in subset:
        lines.append(f"  i{q} : C{q} v");owners[q]=(short,ix)
    save(name,lines+["end Green17BoolProof"])
save("BoolInputModel",["import "+n for _,n in clusters]+["","namespace Green17BoolProof","structure InputModel (v : Nat → Bool) : Prop where"]+[f"  group{i} : {short} v" for i,(short,_) in enumerate(clusters)]+["end Green17BoolProof"])
(out/"initial-map.json").write_text(json.dumps({str(k):v for k,v in owners.items()},separators=(",",":"))+"\n")
(out/"manifest.json").write_text(json.dumps({"pages":[],"scope":"real initial-model components only","all_steps":steps,"all_hints":hints,"original":len(owners)})+"\n")
print("Exact initial obligations",len(original),"groups",len(clusters),"all used clause definitions",len(allused),flush=True)
