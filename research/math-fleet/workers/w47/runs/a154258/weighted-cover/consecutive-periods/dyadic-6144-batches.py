"""Check the remaining T=6144 support by exact discrimination over composite rings."""
import argparse, hashlib, json
from pathlib import Path
from importlib.machinery import SourceFileLoader
shared=SourceFileLoader("ternary_sixth_layer",str(Path(__file__).with_name("ternary-sixth-layer.py"))).load_module()
certify_modulus,verified_input=shared.certify_modulus,shared.verified_input

PAIRS = [(0,2),(2,0),(0,4),(4,0),(2,2),(2,4),(4,2),(4,4)]
def run(index,executable,directory,batches):
    raw = verified_input(directory.parent / "third-largest/joint-census/residue-covers/dyadic-12288-primitive-parts.json", "99614770784163dd870801e0d163ea8215153298")
    old = verified_input(directory/"at-least-two-exceptional.json","22431078ae12bdd7c370562f1140cba3807bf590")
    row=next(r for r in raw["rows"] if r["d"]==6144)
    prior=next(r for r in old["dyadic"]["saved_rows"] if r["D"]==6144)
    rem=int(row["unresolved"])
    for f in prior["details"]:
        p=int(f["s"])
        assert f["certified"] and rem%p==0
        while rem%p==0:rem//=p
    assert prior["tail"]==15 and pow(int(row["prime_lower_bound"]),16)>rem
    assert rem==28191008442176947251556711102170765533631572570069330446380763412467206935482627366157865309333028526312178593331522539837617720091666780716827647
    f=[0,1]
    for _ in range(2,6146):f.append((f[-1]+f[-2])%rem)
    assert f[6144:]==[0,1]
    a,b=PAIRS[index]
    xx=[f[a+6*i] for i in range(1024)]
    yy=[pow(f[b+6*j],2,rem) for j in range(1024)]
    shifts=[(x+y)%rem for x in xx for y in yy]
    assert len(shifts)==1048576
    tree=certify_modulus(rem,shifts,str(executable.resolve()),batches)
    return {"D":6144,"N":2048,"phase":[a,b],"index":index,"points":len(shifts),"cap":batches,"tree":tree}
if __name__=="__main__":
    p=argparse.ArgumentParser();p.add_argument("index",type=int,choices=range(8));p.add_argument("executable",type=Path);p.add_argument("output",type=Path)
    p.add_argument("--batches",type=int,default=96)
    args=p.parse_args();assert 68<=args.batches<=105
    obj=run(args.index,args.executable,Path(__file__).resolve().parent,args.batches)
    args.output.write_text(json.dumps(obj,separators=(",",":"))+"\n")
