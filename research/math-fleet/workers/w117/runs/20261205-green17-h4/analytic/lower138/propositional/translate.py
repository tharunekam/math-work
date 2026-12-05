"""Translate a positive-hint LRAT proof to ordinary Bool elimination and direct Lean applications."""
from pathlib import Path
import argparse, hashlib, json
from collections import defaultdict
p=argparse.ArgumentParser()
p.add_argument("cnf",type=Path);p.add_argument("proof",type=Path);p.add_argument("out",type=Path)
p.add_argument("--size",type=int,default=64)
p.add_argument("--first",type=int,default=0)
p.add_argument("--pages",type=int,default=300)
args=p.parse_args();out=args.out;out.mkdir(parents=True,exist_ok=True)
def save(name,lines):
    (out/(name+".lean")).write_text("\n".join(lines)+"\n")
def expr(c):
    return " → ".join([f"v {abs(l)-1}={'false' if l>0 else 'true'}" for l in c]+["False"])
def names(a,k):return [a+str(i) for i in range(k)]
def dedup(xs):return list(dict.fromkeys(xs))
with args.cnf.open() as f:
    nvar,nbase=map(int,next(f).split()[2:])
    db={i:tuple(map(int,row.split()))[:-1] for i,row in enumerate(f,1)}
assert len(db)==nbase
proof=[];used=set()
with args.proof.open() as f:
    for row in f:
        xs=list(map(int,row.split()));g=xs[0];z=xs.index(0,1);c=tuple(xs[1:z]);hs=xs[z+1:-1]
        assert xs[-1]==0 and g>nbase and g not in db and all(0<h<g and h in db for h in hs)
        db[g]=c;proof.append((g,hs));used.add(g);used.update(hs)
assert proof and not db[proof[-1][0]]
selected=proof[args.first*args.size:(args.first+args.pages)*args.size]
selected_rows={g for g,hs in selected}|{h for g,hs in selected for h in hs}
def group(g):return "BoolClauses"+str(g//512).zfill(3)
def decl(cn,v):
    return f"def C{cn} (v : Nat → Bool) : Prop := "+expr(v) if v else f"def C{cn} (_ : Nat → Bool) : Prop := False"
for gset in sorted({g//512 for g in selected_rows}):
    ids=sorted(g for g in selected_rows if g//512==gset)
    save(group(ids[0]),["import Init","namespace Green17BoolProof"]+[decl(g,db[g]) for g in ids]+["end Green17BoolProof"])
base=["import Init","namespace Green17BoolProof",
      "theorem forceTrue (b : Bool) (h : (b=false) → False) : b=true := by cases b <;> simp_all",
      "theorem forceFalse (b : Bool) (h : (b=true) → False) : b=false := by cases b <;> simp_all",
      "#print axioms forceTrue","#print axioms forceFalse","end Green17BoolProof"]
save("BoolElimBase",base)
pages=[];original_inputs=set()
for pidx in range(args.first,args.first+args.pages):
    batch=proof[pidx*args.size:(pidx+1)*args.size]
    if not batch:break
    use={g for g,hs in batch}|{h for g,hs in batch for h in hs}
    imports=sorted({group(g) for g in use})
    title="BoolSteps"+str(pidx).zfill(4)
    lines=["import BoolElimBase"]+["import "+r for r in imports]+["","namespace Green17BoolProof","set_option maxHeartbeats 0","set_option maxRecDepth 100000",""]
    total_hints=0
    for g,hs in batch:
        c=db[g];unique=dedup(hs);h_names=dict(zip(unique,names("r",len(unique))));ns=names("a",len(c))
        lines+=["theorem step"+str(g)+" (v : Nat → Bool)"]+["    ("+h_names[h]+" : C"+str(h)+" v)" for h in unique]+["    : C"+str(g)+" v := by"]
        if ns:lines.append("  intro "+" ".join(ns))
        assigns={}
        for lit,var in zip(c,ns):
            v=abs(lit);assert v not in assigns;assigns[v]=(lit<0,var)
        for j,h in enumerate(hs):
            original_inputs.add(h) if h<=nbase else None
            rem=[];args2=[]
            for l in db[h]:
                v=abs(l)
                if v not in assigns:
                    rem.append(l);args2.append("x")
                else:
                    val,var=assigns[v];assert val!=(l>0);args2.append(var)
            rhs=h_names[h]+(" "+" ".join(args2) if args2 else "")
            if not rem:
                assert j+1==len(hs);lines.append("  exact "+rhs)
            else:
                assert len(rem)==1 and j+1<len(hs)
                l=rem[0];v=abs(l);name="p"+str(j);prop="true" if l>0 else "false"
                lines.append(f"  have {name} : v {v-1}={prop} := force{prop.title()} (v {v-1}) (fun x => {rhs})")
                assigns[v]=(l>0,name)
        total_hints+=len(hs)
    lines += ["#print axioms step"+str(batch[-1][0]),"end Green17BoolProof"]
    save(title,lines)
    pages.append({"page":pidx,"module":title,"steps":len(batch),"first":batch[0][0],"last":batch[-1][0],"hints":total_hints,"imports":imports,"source_bytes":(out/(title+".lean")).stat().st_size})
spec={"nvar":nvar,"base":nbase,"all_steps":len(proof),"all_hints":sum(len(hs) for _,hs in proof),"empty":proof[-1][0],"original_inputs_used":len(original_inputs),"pages":pages,"source_binding":{str(p.name):hashlib.sha256(p.read_bytes()).hexdigest() for p in [args.cnf,args.proof]}}
(out/"manifest.json").write_text(json.dumps(spec,indent=2)+"\n")
print({"pages":len(pages),"steps":sum(x["steps"] for x in pages),"hints":sum(x["hints"] for x in pages),"bytes":sum(x["source_bytes"] for x in pages),"all_steps":len(proof),"terminal":proof[-1][0]},flush=True)
