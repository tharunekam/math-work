"""Connect independently checked Boolean inference lemmas to their exact original clauses."""
from pathlib import Path
import argparse,json
from collections import defaultdict
p=argparse.ArgumentParser()
p.add_argument("proof",type=Path);p.add_argument("directory",type=Path)
args=p.parse_args();out=args.directory;spec=json.loads((out/"manifest.json").read_text())
def save(name,lines):(out/(name+".lean")).write_text("\n".join(lines)+"\n")
def group(g):return "BoolClauses"+str(g//512).zfill(3)
rows=[];original=set();owners={}
with args.proof.open() as f:
    for line in f:
        xs=list(map(int,line.split()));k=xs.index(0,1);g=xs[0]
        hints=list(dict.fromkeys(xs[k+1:-1]))
        rows.append((g,hints));original.update(h for h in hints if h<=spec["base"])
ids=sorted(original);clusters=[]
for start in range(0,len(ids),64):
    subset=ids[start:start+64];ix=start//64;short=f"Input{ix:03}";name="Bool"+short;clusters.append((short,name))
    imports=sorted({group(h) for h in subset})
    lines=["import "+z for z in imports]+["","namespace Green17BoolProof",f"structure {short} (v : Nat → Bool) : Prop where"]
    for h in subset:
        lines.append(f"  i{h} : C{h} v");owners[h]=(short,ix)
    save(name,lines+["end Green17BoolProof"])
save("BoolInputModel",["import "+n for _,n in clusters]+["","namespace Green17BoolProof","structure InputModel (v : Nat → Bool) : Prop where"]+[f"  group{i} : {short} v" for i,(short,_) in enumerate(clusters)]+["end Green17BoolProof"])
row_page={};cursor=0
for page in spec["pages"]:
    pid=page["page"];batch=rows[cursor:cursor+page["steps"]];cursor+=len(batch)
    assert batch[0][0]==page["first"] and batch[-1][0]==page["last"]
    pages={row_page[h] for _,hs in batch for h in hs if h in row_page}
    lines=["import BoolInputModel","import "+page["module"]]+[f"import BoolFacts{i:04}" for i in sorted(pages)]+["","namespace Green17BoolProof","set_option maxHeartbeats 0","set_option maxRecDepth 100000",""]
    for g,hs in batch:
        lines+=[f"theorem fact{g} (v : Nat → Bool) (input : InputModel v) : C{g} v :=",
                f"  step{g} v"+"".join(f" (input.group{owners[h][1]}.i{h})" if h in owners else f" (fact{h} v input)" for h in hs)]
        row_page[g]=pid
    if batch[-1][0]==spec["empty"]:
        lines+=[f"theorem no_model (v : Nat → Bool) (input : InputModel v) : False := fact{spec['empty']} v input","#print axioms no_model"]
    lines+=["end Green17BoolProof"];save(f"BoolFacts{pid:04}",lines)
assert cursor==len(rows)
(out/"initial-map.json").write_text(json.dumps({str(k):v for k,v in owners.items()},separators=(",",":"))+"\n")
print("Exact original clauses",len(ids),"input groups",len(clusters),"derived",len(rows),"terminal",rows[-1][0])
