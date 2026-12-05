"""Build saturated PARI bases and search all rational origins at recorded word radii."""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations
from math import isqrt, prod
from pathlib import Path
from zipfile import ZipFile
import gzip
import json
import subprocess
import sys
import time

packet = Path(sys.argv[1]).resolve()
results = Path(sys.argv[2]).resolve()
gp = str(Path(sys.argv[3]).resolve())
binary = str(Path(sys.argv[4]).resolve())
results.mkdir(parents=True, exist_ok=True)
ranks = packet / "marked-curve-ranks"

def records(raw):
    return [json.loads(s) for s in raw.splitlines()]

def select_basis(points, torsion, e, primes):
    pivots = {}
    basis = []
    for h, (x, y) in enumerate(torsion + points):
        assert y*y == prod(x-z for z in e)
        column = 0
        for j, r in enumerate(e[:2]):
            v = x-r if x != r else Q(prod(r-z for z in e if z != r))
            unit = abs(v.numerator) * v.denominator
            key = int(v < 0)
            for i, p in enumerate(primes, 1):
                bit = 0
                while unit % p == 0:
                    unit //= p
                    bit ^= 1
                key |= bit << i
            assert isqrt(unit)**2 == unit
            column |= key << (j*(len(primes)+1))
        while column:
            k = column.bit_length()-1
            if k in pivots:
                column ^= pivots[k]
            else:
                pivots[k] = column
                if h >= len(torsion):
                    basis.append((x,y))
                break
    return basis

def coords(p):
    return tuple(map(Q,p))

def pari_basis(abc, basis, e, bound):
    A = -sum(e)
    B = sum(x*y for x,y in combinations(e,2))
    C = -prod(e)
    pts = "[" + ",".join("[" + ",".join(map(str,P)) + "]" for P in basis) + "]"
    code = f"E=ellinit([0,{A},0,{B},{C}]);V={pts};W=ellsaturation(E,V,{bound});U=qflllgram(ellheightmatrix(E,W));\n"
    code += "L=vector(#W,i,[0]);for(i=1,#W,for(j=1,#W,L[i]=elladd(E,L[i],ellmul(E,W[j],U[j,i]))));for(i=1,#L,print(L[i][1],\" \",L[i][2]));\n"
    out = subprocess.run([gp,"-fq","-s","64000000"],input=code,text=True,capture_output=True,timeout=180)
    if out.returncode or "***" in out.stderr:
        raise RuntimeError(f"{abc}: {out.stderr[:800]}")
    reduced = [coords(s.split()) for s in out.stdout.splitlines()]
    assert len(reduced)==len(basis) and all(y*y==prod(x-z for z in e) for x,y in reduced)
    return reduced

def main():
    with ZipFile(ranks/"rank-ledgers.zip") as z:
        old = {tuple(r["abc"]):r for r in records(z.read("independent-heights.jsonl"))}
        rank = {tuple(r["abc"]):r for r in records(z.read("coverage-rank-certs.jsonl"))}
        local = {tuple(r["abc"]):r for r in records(z.read("all-rank-full.jsonl"))}
    third = {tuple(r["abc"]):r for r in json.loads((packet/"three-saturation"/"extension-witnesses.json").read_text())}
    with gzip.open(packet/"two-saturation"/"two-orig-certificates.jsonl.gz","rt") as f:
        src = sorted(map(json.loads,f),key=lambda r:(-len(r["initial"]),r["abc"]))
    retained = {}
    interrupted = []
    with (results/"basis-and-search.jsonl").open("w",buffering=1) as ledger:
        for index, r in enumerate(src):
            start = time.monotonic()
            abc = tuple(r["abc"])
            a,b,c = abc
            D = a*b*c
            e = (-a*b,-a*c,-b*c)
            tor = [coords(p) for p in r["torsion"] if p]
            points = list(map(coords,r["initial"]))
            for step in r["steps"]:
                points[step["replaced_index"]] = coords(step["half"])
            if abc in third:
                points.append(coords(third[abc]["third"]))
            for u,v,y in old[abc]["added"]:
                points.append((D*Q(u,v),D*Q(int(y),v*v)))
            points.extend(map(coords,rank[abc]["added"]))
            rr = rank[abc]["lower"]
            if abc == (1,22861,38406481):
                cert = json.loads((ranks/"last-pari-point.jsonl").read_text())
                q = cert[5]
                points.append((Q(int(cert[6]),q*q),Q(int(cert[7]),q**3)))
                rr = 4
            basis = select_basis(points,tor,e,local[abc]["primes"])
            assert len(basis)==rr
            five = len(r["initial"])==6
            limit = 1000 if five else 100
            reduced = pari_basis(abc,basis,e,limit)
            line = " ".join(map(str,[*e,len(reduced),0,0,len(tor),*(v for p in reduced for v in p),*(v for p in tor for v in (*p,0))]))+"\n"
            rad = (16 if rr>=5 else 22) if five else (9 if rr>=5 else 13)
            rec = dict(abc=abc,saturation_bound=limit,rank=rr,source=[list(map(str,p)) for p in basis],reduced=[list(map(str,p)) for p in reduced])
            for R in (rad,max(4,rad-3)):
                tmp = results/"current-origins.jsonl"
                tmp.unlink(missing_ok=True)
                try:
                    run = subprocess.run([binary,str(R),str(tmp),"all"],input=line,text=True,capture_output=True,timeout=190)
                    assert run.returncode==0 and tmp.stat().st_size, (abc,run.stderr[:200])
                    pool = json.loads(run.stdout)
                    reverse = json.loads(tmp.read_text())
                    rec.update(radius=R,abscissae=pool[1],candidate_pairs=reverse[1],gcd_tests=reverse[6],models=reverse[5])
                    for new,xs in reverse[5]:
                        for x in xs:
                            m = prod(1+a*x for a in new)
                            assert isqrt(m)**2==m
                        retained.setdefault(tuple(new),set()).update(xs)
                    break
                except subprocess.TimeoutExpired:
                    interrupted.append([abc,R])
            if "models" not in rec:
                rec["status"]="both radii timed out"
            rec["seconds"]=round(time.monotonic()-start,2)
            print(json.dumps(rec,separators=(",",":")),file=ledger)
            if (index+1)%25==0 or five:
                print(index+1,"of",len(src),"six-mark models",sum(len(v)>=6 for v in retained.values()),flush=True)
    summary = dict(sources=len(src),timeouts=interrupted,models=[[a,sorted(v)] for a,v in sorted(retained.items())],six=[[a,sorted(v)] for a,v in sorted(retained.items()) if len(v)>=6])
    (results/"summary.json").write_text(json.dumps(summary,separators=(",",":"))+"\n")
    print("Six-mark witnesses",summary["six"])

if __name__=="__main__":
    main()
