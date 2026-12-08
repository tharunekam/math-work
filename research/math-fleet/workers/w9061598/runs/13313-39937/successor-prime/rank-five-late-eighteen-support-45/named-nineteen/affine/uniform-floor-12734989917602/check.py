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

claimed=sorted([tuple(map(int,s)) for s in plan["domain"]]+[tuple(map(int,s)) for s in plan["gaps"]])
assert claimed[0][0]==112770423362 and claimed[-1][1]==12734989917602
assert all(a[1]+1==b[0] for a,b in zip(claimed,claimed[1:]))
verified_terms=0
for i in args.indices:
    row=plan["intervals"][i]
    first,last,count,step=map(int,[row[k] for k in ("first","last","count","stride")])
    assert list(map(str,(first,last)))==plan["domain"][i]
    assert step==1 and first+count-1==last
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
    print("verified",i,count,flush=True)
(args.output/"complete.json").write_text(json.dumps({"indices":args.indices,"terms":verified_terms,"gcd":1},indent=2)+"\n")
print("complete",args.indices,verified_terms,flush=True)
