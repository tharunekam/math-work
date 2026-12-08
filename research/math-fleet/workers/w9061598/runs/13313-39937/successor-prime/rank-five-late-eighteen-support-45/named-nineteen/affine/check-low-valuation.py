"""Run each assigned dyadic progression and verify every factor and closed endpoint."""
import argparse
import json
import math
import pathlib
import subprocess
import sys

parser = argparse.ArgumentParser()
parser.add_argument("executable", type=pathlib.Path)
parser.add_argument("plan", type=pathlib.Path)
parser.add_argument("output", type=pathlib.Path)
parser.add_argument("valuations", nargs="+", type=int)
args = parser.parse_args()
exe = str(args.executable.resolve())
args.output.mkdir(exist_ok=True, parents=True)
plan = json.loads(args.plan.read_text())
C = (2**3328 + 1) // ((2**256 + 1) * 13313 * 39937)

def binary_order(x):
    return (x & -x).bit_length() - 1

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

for case in plan["completeSectors"]:
    val = case["valuation"]
    if val not in args.valuations:
        continue
    checked = 0
    for i, row in enumerate(case["ranges"]):
        first, last, count, step = map(int, [row[k] for k in ("first","last","count","stride")])
        assert first + (count-1)*step == last
        assert binary_order(26626*(13313+39936*first)-2) == val
        assert binary_order(26626*(13313+39936*last)-2) == val
        # Keep the packed multiplication under the memory of a standard hosted runner.
        block = 1 << max(8,min(17,(count.bit_length()-1)//2))
        print("start",val,i,first,last,count,step,block,flush=True)
        lines = subrun([first,count,step,block],args.output/f"valuation-{val}-gap-{i}.txt")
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
        checked += count
        print("verified",val,i,count,flush=True)
    assert checked == int(case["total"])
    (args.output/f"valuation-{val}-complete.json").write_text(json.dumps({"v2":val,"count":checked,"gcd":1,"ranges":case["ranges"]},indent=2)+"\n")
    print("complete",val,checked,flush=True)
