"""Verify the ordinary parent rosters, their exact small-hole cuts and the signed bounds."""
import gzip
import hashlib
import itertools
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent


def run(args, **kwargs):
    return subprocess.run(args, check=True, capture_output=True, **kwargs)


def raw(lines):
    return "".join(s+"\n" for s in lines).encode()


def main():
    given = {}
    for name in ["zip10.json.gz", "zip11.json.gz"]:
        with gzip.open(ROOT / name, "rt") as fp:
            given.update(json.load(fp))
    tables = {}
    with tempfile.TemporaryDirectory() as temp:
        d = Path(temp)
        for prog, files, compiler in [
            ("links", ["enumerate-stream.c", "emit-stream.c"], os.getenv("CC", "cc")),
            ("joint", ["joint-filter.c"], os.getenv("CC", "cc")),
            ("unique", ["unique.cpp"], os.getenv("CXX", "c++")),
        ]:
            run([compiler, "-O3", "-std=c++17" if prog == "unique" else "-std=c11",
                 *[ROOT / f for f in files], "-o", d / prog])
        def unique(n, b):
            return run([d / "unique", str(n)], input=b).stdout
        def extend(n, e, b):
            source = d / "parents.txt"
            source.write_bytes(b)
            p = run([d / "links", str(n), str(e), str(2**64-1), source, "-", "-"])
            assert b"complete=1" in p.stderr
            assert int(re.search(rb"links=(\d+)", p.stderr)[1]) == p.stdout.count(b"\n")
            return p.stdout
        def joint(n, h, b):
            p = run([d / "joint", str(n), "0", str(h)], input=b)
            assert int(re.search(rb"parents=(\d+)", p.stderr)[1]) == b.count(b"\n")
            assert int(re.search(rb"feasible=(\d+)", p.stderr)[1]) == p.stdout.count(b"\n")
            return p.stdout
        def get(n, e):
            return raw(given.get(f"s{n}e{e}", []))
        triples = list(itertools.combinations(range(5), 3))
        faces = [sum(1 << i for i,t in enumerate(triples) if set(t) <= set(q))
                 for q in itertools.combinations(range(5), 4)]
        legal = [m for m in range(1 << 10) if all(f&m != f for f in faces)]
        assert max(m.bit_count() for m in legal) == 7
        previous = raw(["".join(str(m >> i & 1) for i in range(10))
                        for m in legal if m.bit_count() == 7])
        upper = {5:7, 6:14, 7:23, 8:36, 9:54, 10:75, 11:102}
        lower = {6:13, 7:22, 8:35, 9:52, 10:74, 11:101}
        for n in range(6,12):
            following = []
            for e in range(lower[n], n*upper[n-1]//(n-3)+1):
                ex = unique(n, extend(n-1, e, previous))
                ref = get(n, e)
                assert unique(n,ref)==ref and unique(n,ref+ex)==ref
                assert ref.count(b"\n")==ex.count(b"\n")
                assert bool(ex)==(e<=upper[n])
                tables[f"parent-{n}-{e}"] = ref.count(b"\n")
                following.append(ref)
            previous = b"".join(following)
        e73 = unique(10,extend(9,73,b"".join(get(9,e) for e in [52,53,54])))
        assert e73.count(b"\n")==71486
        for n,e,h,count in [(10,73,4,1137),(10,74,4,186),(10,75,6,20),
                            (11,101,7,217),(11,102,9,40)]:
            parent = e73 if e==73 else get(n,e)
            assert not joint(n,h-1,parent)
            pos = joint(n,h,parent)
            assert pos.count(b"\n")==count
            tables[f"minimum-{n}-{e}"] = {"minimum":h,"types":count}
        j = joint(9,2,get(9,52)).decode().splitlines()
        masks=[sum(1<<i for i in t) for t in itertools.combinations(range(9),3)]
        words=[[i for i,b in zip(masks,s,strict=True) if b=="1"] for s in j]
        assert len(words)==22 and words==json.loads((ROOT/"e52-h2.json").read_text())
        tables["E52-H2-parents"]=len(words)
    for name, n, bound in [("ordinaryMinusTwiceHoles",10,67),("ordinaryMinusHoles",11,95)]:
        seq = {n:bound}
        for k in range(n+1,18):
            seq[k]=k*seq[k-1]//(k-3)
        tables[name]=seq
    print(json.dumps(tables,indent=2))


if __name__ == "__main__":
    main()
