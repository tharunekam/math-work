"""Reconstruct the completed rank-44 omitted-29 shards and their integer certificates."""
import argparse
import concurrent.futures
import hashlib
import json
import os
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
WIDTH = 307
BASE = (3, 5, 7, 11, 13, 17, 19)
PERIOD = 4_849_845
def prime(n):
    return n >= 2 and all(n % d for d in range(2, int(n**0.5) + 1))

def check_weights(a, value, fixed=BASE):
    stock = []
    private = {p: [] for p in fixed}
    for x in range(1, WIDTH + 1):
        owners = [p for p in fixed if (a + x) % p == 0]
        if not owners:
            stock.append(x)
        elif len(owners) == 1:
            private[owners[0]].append(x)
    kind = value["kind"]
    if kind == "forced-private":
        return any(len(hits) < 2 for hits in private.values())
    if kind == "unresolved":
        return False
    scale = value.get("scale", 1)
    weights = value.get("weights", [0] * len(stock))
    assert len(weights) == len(stock) and isinstance(scale, int) and scale > 0
    assert all(type(w) is int and 0 <= w <= scale for w in weights)
    delta = sum(weights) - (43 - len(fixed)) * scale
    for p in range(23, WIDTH, 2):
        if not prime(p) or p == 29 or p in fixed:
            continue
        counts = [0]*p
        sums = [0]*p
        for x, w in zip(stock, weights):
            counts[x % p] += 1
            sums[x % p] += w
        for possible in private.values():
            taken = [0]*p
            for x in possible:
                taken[x % p] += 1
            for r in range(p):
                if len(possible) - taken[r] < 2:
                    counts[r] = 0
        allowed = [v for n, v in zip(counts, sums) if n >= 2]
        if p == 23:
            if kind == "compulsory-23-blocked":
                return len(allowed) == 0
            assert allowed
            delta -= max(allowed) - scale
        else:
            delta -= max(0, max(allowed, default=0) - scale)
    assert kind == "weights"
    return delta == value["margin"] and delta > 0

def split_at_31(phase, record, binary, require_full):
    assert record["phase"] == phase
    rows = dict(record["direct"])
    weights = {int(key): value for key, value in record["weighted"].items()}
    assert not set(rows).intersection(weights)
    assert sorted(set(rows) | set(weights)) == list(range(-1, 31))
    for residue, n in rows.items():
        if binary:
            run = subprocess.run([binary, "--split31", str(phase), str(residue), str(record["budget"])],
                                 capture_output=True, text=True, check=True)
            assert list(map(int, run.stdout.split())) == [0, n]
        elif require_full:
            raise AssertionError("use --native for the rank-44 branch checks")
    for residue, data in weights.items():
        lift = data["z"]
        assert residue >= 0 and lift % (23*PERIOD) == phase
        assert (lift + residue) % 31 == 0
        assert check_weights(lift, data["certificate"], (*BASE,23,31))
    return 1 + sum(rows.values()) + len(weights)

def dispatch(binpath, args):
    run = subprocess.run([binpath, *map(str,args)], check=True, capture_output=True, text=True)
    return run.stdout.splitlines()

def scan_one(item):
    binary, lo, hi = item
    pending = set()
    sparse = {}
    result = None
    for line in dispatch(binary, (lo,hi,1200)):
        name, *args = line.split()
        if name=="W":
            raise AssertionError("positive witness: "+line)
        values = list(map(int,args))
        if name=="U":
            assert values[0] not in pending
            pending.add(values[0])
        elif name=="N":
            assert values[0] not in sparse
            sparse[values[0]]=values[1]
        else:
            assert name=="T" and len(values)==2 and result is None
            result=values
    assert result and not set(sparse).intersection(pending)
    return pending, result, sum(n-1 for n in sparse.values())

def check_root(a, entry, binary):
    if "split23" not in entry:
        assert check_weights(a,entry)
        return
    row=entry["split23"]
    direct=dict(row["direct"])
    rest={int(k):v for k,v in row["remaining"].items()}
    assert not set(direct).intersection(rest)
    assert set(direct)|set(rest)=={a+t*PERIOD for t in range(23)}
    for t,nodes in direct.items():
        assert dispatch(binary, ("--lift",t,row["budget"])) == [f"0 {nodes}"]
    for t,value in rest.items():
        if "split31" in value:
            split_at_31(t,value["split31"],binary,True)
        else:
            assert check_weights(t,value,(*BASE,23))

def main():
    import sys
    if len(sys.argv)!=2: raise SystemExit("python3 verify.py /path/to/compiled/check")
    binary=str(Path(sys.argv[1]).resolve())
    packet=json.loads((HERE/"residue-certificates.json").read_text())
    certs={int(k):v for k,v in packet["root"].items()}
    front=(PERIOD-WIDTH-1)//2+1
    ranges=[(binary,a,min(front,a+32768)) for a in range(0,front,32768)]
    ranges.append((binary,PERIOD-WIDTH,PERIOD-WIDTH//2))
    slots=min(os.cpu_count() or 1,6)
    with concurrent.futures.ThreadPoolExecutor(max_workers=slots) as pool:
        result=list(pool.map(scan_one,ranges))
    pending=set().union(*(x[0] for x in result))
    reps=sum(x[1][0] for x in result)
    cheap=sum(x[1][1] for x in result)
    states=reps-len(pending)+sum(x[2] for x in result)
    assert pending==set(certs) and len(pending)==2278
    assert (reps,cheap,states)==(2424923,2184339,8793278)
    for a,v in certs.items(): check_root(a,v,binary)
    assert len(ranges)==75 and reps==(PERIOD+1)//2
    print(f"All {reps:,} reflected phases excluded in {len(ranges)} ranges, "
          f"including {len(certs):,} weighted or multi-level exclusions.")
if __name__=="__main__":
    main()
