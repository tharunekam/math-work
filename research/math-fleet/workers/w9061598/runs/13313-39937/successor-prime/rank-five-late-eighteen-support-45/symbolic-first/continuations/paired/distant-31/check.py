"""Check every k in each assigned unconditional range by exact products."""
import argparse
import json
import math
import pathlib
import subprocess
p=argparse.ArgumentParser()
p.add_argument("executable",type=pathlib.Path)
p.add_argument("plan",type=pathlib.Path)
p.add_argument("output",type=pathlib.Path)
p.add_argument("indices",type=int,nargs="+")
args=p.parse_args()
exe=str(args.executable.resolve())
args.output.mkdir(exist_ok=True,parents=True)
plan=json.loads(args.plan.read_text())
C=(2**3328+1)//((2**256+1)*13313*39937)
def subrun(params, path):
    with path.open("w", encoding="ascii") as out:
        subprocess.run([exe, *map(str, params)], stdout=out, check=True)
    return path.read_text().splitlines()

for i, (start, size, step, block) in enumerate([
    (0, 1, 1, 2), (123, 19, 5, 64),
    (1000023, 65536, 31, 128), (9182736450, 984749, 256, 1024),
    (77300001, 1258243, 512, 512),
]):
    line, = subrun([start, size, step, block, "control"], args.output / f"control-{i}.txt")
    marker, a, n, st, b, raw, gc = line.split()
    assert marker == "FINAL" and list(map(int,(a,n,st,b))) == [start,size,step,block]
    direct = 1
    term = 13313 + 39936 * start
    for _ in range(size):
        direct = direct * term % C
        term += 39936 * step
    assert int(raw) == direct and int(gc) == math.gcd(C, direct) == 1
print("C++ and Python direct controls passed", flush=True)

bins=plan["bins"]
targets=sorted((int(z[3]),int(z[4])) for z in plan["origins"])
excluded=[tuple(map(int,r)) for r in plan["removed"]]
def unite(rows):
    out=[]
    for a,b in sorted(rows):
        if out and a<=out[-1][1]+1:
            out[-1][1]=max(out[-1][1],b)
        else:
            out.append([a,b])
    return out
full=unite(targets)
for l,h in excluded:
    nxt=[]
    for a,b in full:
        if h<a or l>b:
            nxt.append([a,b])
        else:
            if a<l: nxt.append([a,l-1])
            if b>h: nxt.append([h+1,b])
    full=nxt
assert len(targets)==31 and len(full)==32
allrows=[list(map(int,row)) for sector in bins for row in sector["rows"]]
assert sorted([a,b] for a,b,count in allrows)==sorted(full)
assert sum(b-a+1 for a,b,count in allrows)==int(plan["total"])==3622700045946
assert len(args.indices)==1
sector=bins[args.indices[0]]
verified_terms=0
for i,row in enumerate(sector["rows"]):
    first,last,count=map(int,row)
    step=1
    assert first>12734989917602 and first+count-1==last
    block = 1 << max(8,min(17,(count.bit_length()-1)//2))
    print("start",i,first,last,count,step,block,flush=True)
    lines = subrun([first,count,step,block],args.output/f"range-{i}.txt")
    total = 1
    used = 0
    for entry in lines[:-1]:
        kind,a,n,st,prod,gc = entry.split()
        a,n,st,prod,gc = map(int,(a,n,st,prod,gc))
        assert kind == "BLOCK" and a == first+used*step and st==step and n>0
        assert math.gcd(prod,C)==gc==1
        total = total*prod%C
        used += n
    kind,a,n,st,b,prod,gc = lines[-1].split()
    assert kind == "FINAL" and tuple(map(int,(a,n,st,b))) == (first,count,step,block)
    assert used==count and total==int(prod) and math.gcd(C,total)==int(gc)==1
    verified_terms+=count
    print("verified",sector["i"],i,count,flush=True)
assert verified_terms==int(sector["terms"])
(args.output/"complete.json").write_text(json.dumps({"sector":sector["i"],"terms":verified_terms,"gcd":1},indent=2)+"\n")
print("complete",sector["i"],verified_terms,flush=True)
