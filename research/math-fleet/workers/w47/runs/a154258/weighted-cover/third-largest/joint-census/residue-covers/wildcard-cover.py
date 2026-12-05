"""Replay a weight-nine sector against the exact wildcard relaxation."""
import argparse
import itertools
import json
from pathlib import Path
import random
import subprocess
import time


def serialize(n, quota, columns):
    lines = [f"{n} {len(columns)} {quota}"]
    for column in columns:
        lines.append(str(1+max(column))+" "+" ".join(map(str,column)))
    return "\n".join(lines)+"\n"


def run(binary,n,quota,columns,timeout=None):
    test = subprocess.run([str(binary)],input=serialize(n,quota,columns),text=True,
                          capture_output=True,timeout=timeout,check=True)
    return json.loads(test.stdout)


def selftest(binary):
    rng = random.Random(184733)
    for i in range(600):
        n = rng.randint(1,16)
        k = rng.randrange(6)
        quota = rng.randrange(n+1)
        widths = [rng.randint(1,min(n,5)) for _ in range(k)]
        cols = [[rng.randrange(w) for _ in range(n)] for w in widths]
        receipt = run(binary,n,quota,cols)
        actual = receipt["feasible"]
        if actual and "choices" in receipt:
            assert len(receipt["choices"])==k
            assert sum(all(col[r]!=v for col,v in zip(cols,receipt["choices"])) for r in range(n))<=quota
        expected = any(sum(all(col[r]!=v for col,v in zip(cols,choice)) for r in range(n))<=quota
                       for choice in itertools.product(*[range(w) for w in widths]))
        assert actual==expected,(i,n,quota,cols,expected,actual)
    print("600 random small matrices matched complete residue enumeration",flush=True)


def fibonacci(index):
    a,b=0,1
    for _ in range(index):
        a,b=b,a+b
    return a


def search(args):
    root=args.directory
    dest=root/"native-sectors"
    dest.mkdir(exist_ok=True)
    cases=json.loads((root/"cases.json").read_text())
    legacy=json.loads((root/"sector-results.json").read_text()) if (root/"sector-results.json").exists() else {}
    sample=json.loads((root/f"points-{args.parity}.json").read_text())
    points=sample["points"]
    values=[fibonacci(s)+fibonacci(t)**2 for s,t in points]
    n=len(values)
    assert n==sample["N"]==len(set(values))
    columns={}
    # Give the small-modulus Python replay an independent opportunity. Check the
    # highest wildcard budgets first so a single difficult case cannot hold all others.
    for m,case in sorted(cases.items(),key=lambda item:(-item[1]["quota"],int(item[0]))):
        if case["quota"]>n: continue
        tag=f"{args.parity}/{m}"
        file=dest/f"{args.parity}-{m}.json"
        older=legacy.get(tag)
        if (older and older["feasible"] is False) or (file.exists() and not json.loads(file.read_text())["feasible"]):continue
        if file.exists() and json.loads(file.read_text())["samples"]>=n: continue
        for q in case["ps"]:
            if q not in columns:
                v=[x%q for x in values]
                keys={y:i for i,y in enumerate(sorted(set(v)))}
                columns[q]=[keys[y] for y in v]
        began=time.monotonic()
        try: result=run(args.binary,n,case["quota"],[columns[q] for q in case["ps"]],args.seconds)
        except subprocess.TimeoutExpired:
            print(f"defer {tag} at {n} samples",flush=True)
            continue
        row=dict(parity=args.parity,M=int(m),samples=n,wildcards=case["quota"],primes=len(case["ps"]),
                 seconds=round(time.monotonic()-began,3),**result)
        pending=file.with_suffix(".part")
        pending.write_text(json.dumps(row,sort_keys=True)+"\n")
        pending.replace(file)
        print(json.dumps(row),flush=True)


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary",type=Path)
    parser.add_argument("directory",type=Path)
    parser.add_argument("--parity",type=int,choices=[0,1],default=0)
    parser.add_argument("--seconds",type=float,default=60)
    parser.add_argument("--self-test",action="store_true")
    args=parser.parse_args()
    if args.self_test:selftest(args.binary)
    else:search(args)
