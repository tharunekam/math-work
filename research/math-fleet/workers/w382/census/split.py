"""Split the exact suffix search into independently kernel-checkable prefix cases."""
import argparse
import hashlib
import json
from pathlib import Path
import sys

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/"search"))
from dense_catalogue import high_masks,sparse


def write_module(dest,name,imports,decls):
    source="".join("import "+m+"\n" for m in imports)
    source+="\nnamespace Erdos142Interval90.DenseCatalogue\n\n"
    source+="open FourTermInterval FourTermInterval.Extrema Erdos142Interval90.TruthColumns\n"
    source+="set_option maxHeartbeats 0\nset_option maxRecDepth 32768\n\n"
    source+="\n\n".join(decls)+"\n\nend Erdos142Interval90.DenseCatalogue\n"
    (dest/(name+".lean")).write_text(source)


def allowed(mask,top):
    return all(not all(i>=0 and mask>>i & 1 for i in (top-d,top-2*d,top-3*d))
               for d in range(1,top//3+1))


def build(dest,n,k,depth=10,group=12):
    dest.mkdir(exist_ok=True,parents=True)
    words=list(high_masks(n,k))
    prefix="Dense"+str(n)
    data=prefix+"Data"
    catalog="catalogue"+str(n)
    rootns="Erdos142Interval90.DenseCatalogue."
    write_module(dest,data,["CompressedCatalogue"],[
        f"def {catalog} : Catalogue :=\n  {sparse(words)}",
        f"theorem size{n} : {catalog}.size = {len(words)} := by decide +kernel"])
    outputs=[data]
    levels=[[(0,0)]]
    for i in range(depth):
        tier=[]
        for _,m in levels[-1]:
            if n-i < max(0,k-m.bit_count()):
                continue
            tier.append((i+1,m))
            if allowed(m,i):
                tier.append((i+1,m | 1<<i))
        levels.append(tier)
    locations={}
    counts=[]
    for i in range(depth,-1,-1):
        tier=levels[i]
        counts.append(len(tier))
        for start in range(0,len(tier),group):
            key=f"{prefix}Level{i:02}Part{start//group:03}"
            deps={data}
            proofs=[]
            for _,m in tier[start:start+group]:
                prior=[j for j in reversed(range(i)) if m>>j & 1]
                r=n-i
                need=max(0,k-m.bit_count())
                name=f"c{n}_{i}_{m}"
                prop=f"classify id {catalog}.words {r} {i} {prior} {m} {need} = true"
                if i==depth or r<need:
                    code="by decide +kernel"
                else:
                    off,src=locations[i+1,m];deps.add(src)
                    if allowed(m,i):
                        on,src=locations[i+1,m | 1<<i];deps.add(src)
                        take="(Or.inr "+on+")"
                    else:
                        take="(Or.inl (by decide +kernel))"
                    code=f"Catalogue.combine_search (r := {r-1}) (i := {i}) (prior := {prior}) (need := {need}) (code := {m}) {off} {take}"
                proofs.append(f"theorem {name} : {prop} :=\n  {code}")
                locations[i,m]=name,key
            write_module(dest,key,sorted(deps),proofs)
            outputs.append(key)
    root,src=locations[0,0]
    final=prefix+"Census"
    write_module(dest,final,[src],[
      f"theorem census{n} {{s : Nat → Bool}} (hf : Free s {n}) (enough : {k} ≤ count s 0 {n}) :\n"
      f"    ∃ i < {len(words)}, {catalog}.entry i = mask s 0 {n} := by\n"
      f"  simpa only [size{n}] using {catalog}.census_of_search hf enough {root}",
      f"#print axioms census{n}"])
    outputs.append(final)
    return {"width":n,"minimum_population":k,"catalogue_size":len(words),
            "prefix_depth":depth,"group_size":group,"states_deepest_first":counts,
            "source_sha256":{f:hashlib.sha256((dest/(f+".lean")).read_bytes()).hexdigest() for f in outputs},
            "final_declaration":rootns+f"census{n}"}


if __name__=="__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("directory",type=Path)
    cli.add_argument("--width",type=int,choices=[22,23],required=True)
    cli.add_argument("--depth",type=int,default=10)
    cli.add_argument("--group",type=int,default=12)
    args=cli.parse_args()
    k={22:13,23:14}[args.width]
    print(json.dumps(build(args.directory,args.width,k,args.depth,args.group),indent=2))
