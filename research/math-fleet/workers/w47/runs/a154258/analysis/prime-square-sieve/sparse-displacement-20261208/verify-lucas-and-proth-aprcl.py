"""Reconstruct each subject from independent Fibonacci/Lucas arithmetic before deterministic APRCL."""
from pathlib import Path
import hashlib
import json
import os
import subprocess
import sys

HERE = Path(__file__).resolve().parent
BASE = HERE.parents[2]
RINGS = BASE / "six-spoke-shearer/reconstructed-inputs"

def fibonacci(n):
    a, b = 0, 1
    for _ in range(n):
        a, b = b, a + b
    return a

def lucas(n):
    return 2 * fibonacci(n + 1) - fibonacci(n)

def subjects(mode):
    if mode == "lucas":
        spec = json.loads((RINGS / "1119-partial-orders.json").read_text())
        lower = lucas(221) * lucas(377) * lucas(493) * lucas(1) * 192271
        upper = lucas(6409) * lucas(13) * lucas(17) * lucas(29)
        n, remainder = divmod(upper, lower)
        assert remainder == 0 and str(n) == spec["cofactor"] and len(str(n)) == 1119
        assert all(192271 % k for k in range(2, 439))
        return [(n, {"index": 6409, "other_prime": 192271})]
    plan = json.loads((HERE / "prime-residual-candidates.json").read_text())
    row = next(x for x in plan["roots"] if x["B"] == 128)
    roots = json.loads((HERE / "proth-simultaneous.json").read_text())
    root = next(x for x in roots if x["B"] == 128)
    m, k, w = map(int, (root["m"], root["k"], root["w"]))
    assert 0 < k < 2**root["a"] and k % 2 and m == 1 + k * 2**root["a"]
    assert pow(w, (m-1)//2, m) == m-1 and str(m) == row["m"]
    expected = set()
    for i in range(2, 20):
        for j in range(2, 20):
            a, b = fibonacci(i), fibonacci(j)
            if a+b*b <= 128 and (a | b) % 2:
                expected.add(a+b*b)
    assert fibonacci(20) > 128
    seen = set()
    targets = []
    for idx, g in enumerate(row["groups"]):
        d, p = int(g["displacement"]), int(g["r"])
        assert p == m*m-d and d > 128 and 3 <= p and p % 2
        for v in g["rows"]:
            i, j, s, t = [v[z] for z in ("i","j","s","t")]
            assert min(i,j,s,t) >= 2
            a,b,c,e = map(fibonacci, (i,j,s,t))
            u = v["u"]
            assert a+b*b == u and u not in seen and (a | b) % 2
            assert m*m+u < (m+1)**2 and m*m+u == p+c+e*e and (c | e) % 2
            seen.add(u)
        targets.append((p, {"group":idx,"displacement":str(d),"inputs":g["rows"]}))
    assert seen == expected and len(seen) == 37
    return targets[int(mode)::3]

def main():
    mode = sys.argv[1]
    target = Path("receipt")
    target.mkdir(exist_ok=True)
    version = subprocess.check_output(["dpkg-query","-W","-f=${Version}","libflint-dev"], text=True)
    out = []
    for p, metadata in subjects(mode):
        command = [str(Path("prime-aprcl").resolve()), str(p), str(min(8, len(os.sched_getaffinity(0))))]
        result = subprocess.run(command, text=True, capture_output=True)
        print(result.stdout, result.stderr, flush=True)
        if result.returncode != 0 or "APRCL proved_prime=1," not in result.stdout:
            raise RuntimeError("APRCL failed " + str(metadata))
        out.append(dict(subject=str(p),metadata=metadata,command=command,exit=result.returncode,stdout=result.stdout,stderr=result.stderr))
        doc=dict(source=os.environ["MATH_SOURCE"],run=os.environ["GITHUB_RUN_ID"],flint=version,verified=out)
        buf=(json.dumps(doc,indent=2)+"\n").encode()
        (target/("aprcl-"+mode+".json")).write_bytes(buf)
        print("receipt part",len(out),hashlib.sha256(buf).hexdigest(),flush=True)
if __name__=="__main__":
    main()
