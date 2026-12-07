#!/usr/bin/env python3
"""Reconcile the signed pair-sum census, unit certificates, and sharp total gate."""
from collections import Counter
import json
from pathlib import Path
import re
import runpy
import subprocess

HERE = Path(__file__).resolve().parent
VERIFY = HERE.parents[1] / "verification"


def read_json(path):
    return json.loads(path.read_text())


def rank(matrix, p):
    a = [[x % p for x in row] for row in matrix]
    i = 0
    for k in range(len(a[0])):
        choices = [j for j in range(i, len(a)) if a[j][k]]
        if not choices:
            continue
        j = choices[0]
        a[i], a[j] = a[j], a[i]
        for j in range(i+1, len(a)):
            scale = a[j][k] * pow(a[i][k], -1, p) % p
            a[j] = [(x-scale*y) % p for x,y in zip(a[j], a[i])]
        i += 1
    return i


def ideal_certificates():
    unit = VERIFY/"complete-unit-ideal-screen"
    routes = read_json(HERE/"unit-routes.json")
    table = {(row["j"], row["id"], int(row["h"])): [int(x) for x in row["F"]]
             for row in routes}
    assert len(table) == len(routes) == 35
    audit = (unit/"UnitTableAudit.log").read_text().splitlines()
    declarations = {}
    for line in audit:
        match = re.fullmatch(r"'W9061577\.UnitTable\.([mp])(\d+)_c(\d+)_h(\d+)\.equivalent' depends on axioms: \[(.*)\]", line)
        assert match, line
        sign,j,i,h,axioms = match.groups()
        key = ((-1 if sign=="m" else 1)*int(j), int(i), int(h))
        assert key not in declarations
        assert set(axioms.split(", ")) <= {"propext", "Classical.choice", "Quot.sound"}
        declarations[key] = True
    assert declarations.keys() == table.keys()
    assert "zero diagnostics" in (unit/"lean-receipt.txt").read_text()
    assert not (unit/"UnitTable.log").read_text().strip()

    baseline = read_json(HERE/"coverage-256.json")
    assert baseline["closedThrough256"] == 499
    used = runpy.run_path(str(HERE/"unit-census-256.py"))["verify_plus206"]()
    independent = json.loads(subprocess.check_output(
        ["node", str(HERE/"all-principal-independent.mjs")], text=True))
    for row in read_json(unit/"results.json"):
        j,i,h = row["j"],row["id"],row["h"]
        key = (j,i,h)
        assert key not in used and table[key] == row["F"]
        if row["result"] == "certified-nonprincipal":
            name,order,ell,witness = row["certificate"]
            assert name==row["result"] and order>0 and order%ell==0
            assert all(ell%k for k in range(2,int(ell**0.5)+1))
            dim = 4 if ell==2 else 3
            assert len(witness)==dim and all(len(vec)==dim for _,_,vec in witness)
            assert rank([vec for _,_,vec in witness],ell)==dim
            gp = (unit/f"residues/case_{j}_{i}_{h}.log").read_text().splitlines()
            labels = [json.loads(s) for s in gp if s.startswith('["certified-nonprincipal",')]
            assert labels==[row["certificate"]]
            used[key] = "nonprincipal ideal"
        else:
            assert row["result"]=="principal table"
            check=independent.pop(f"{j}_{i}_{h}")
            assert check["rules"] >= 1 and len(check["empty"]) == 2
            used[key]="incompatible unit characters"
    assert not independent
    necessary={key for key in table if key[0] in baseline["remaining"]}
    assert len(used)==30 and necessary==used.keys()
    closed=sorted({k[0] for k in used})
    assert closed==baseline["remaining"]
    return baseline["closedThrough256"]+len(closed), dict(Counter(used.values())), closed


def verify_total():
    directory = VERIFY/"total-20-billion"
    summary = read_json(directory/"summary.json")
    height=128_000_000_000
    counts=Counter()
    groups={}
    next_low=10_000_000_001
    for band in summary["bands"]:
        lo,hi,cap=band["lo"],band["hi"],band["cap"]
        assert lo==next_low and lo<=hi
        assert cap==(hi**3+210768)//(6*height*(height-3*hi//2))
        groups[lo]={"hi":hi,"end":cap,"next":65,"count":0,"expect":band["shards"]}
        next_low=hi+1
    assert next_low==20_000_000_001
    for line in (directory/"receipts.jsonl").read_text().splitlines():
        row=json.loads(line)
        binary,mode,n,lo,hi,H,a,b=row["argv"]
        assert (binary,mode,n,row["exit"])==("./total","--total","8782",0)
        lo,hi,H,a,b=map(int,(lo,hi,H,a,b))
        g=groups[lo]
        assert H==height and g["hi"]==hi and g["next"]==a and a<=b
        prefix=f"total 8782 {a} {b} {lo} {hi} excludedHeight={H} "
        assert row["stdout"].startswith(prefix)
        metrics=dict(s.split("=") for s in row["stdout"][len(prefix):].split())
        assert metrics.keys()==summary["counts"].keys()
        assert int(metrics["unsignedJ"])==b-a+1 and int(metrics["witnesses"])==0
        counts.update({k:int(v) for k,v in metrics.items()})
        g["next"],g["count"]=b+1,g["count"]+1
    assert counts==summary["counts"] and all(g["next"]==g["end"]+1 and
            g["count"]==g["expect"] for g in groups.values())
    return sum(g["count"] for g in groups.values()),dict(counts)


def threshold(a,H):
    def margin(t):
        return 6*a*((H-a)**2-(t+a)**2)-(t**3-t+210768)
    lo,hi=0,H
    while lo<hi:
        mid=(lo+hi+1)//2
        if margin(mid)>=0: lo=mid
        else: hi=mid-1
    t=lo if lo%2 else lo-1
    assert margin(t)>=0>margin(t+2)
    return [H,t,margin(t),margin(t+2)]


if __name__=="__main__":
    total,methods,closed=ideal_certificates()
    shards,counts=verify_total()
    assert total==513
    print(json.dumps({
        "previousClosed":499,"additionalSignedFibers":closed,"closedThrough256":total,
        "remainingThrough256":[],"last30QuarticCases":methods,"totalShards":shards,
        "totalCounters":counts,"minimumAbsTotal":20_000_000_001,
        "minimumPairSemisumMagnitude":257,"minimumAbsOddCoordinate":20_000_000_515,
        "conditionalHeightMargins":[threshold(257,H) for H in (128_000_000_000,256_000_000_000)]
    },indent=2))
