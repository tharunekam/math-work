"""Verify every nonclassical surviving-base orbit with dyadic torus projection in degree 46."""
import argparse
import csv
import json
import runpy
import subprocess
import sys
from pathlib import Path

P=Path(__file__).resolve().parent
helpers=runpy.run_path(str(P/"verify_finished.py"))
known,norm,q,M=map(helpers.__getitem__,["known","norm","q","M"])
cubic=runpy.run_path(str(P/"cubic_trace.py"))["witness"]
base_file=P.parent/"degree46/positive-base23.csv"
with base_file.open() as f:
    bases={int(r["d"]) for r in csv.DictReader(f) if int(r["uniformity_or_lower_bound"])==2}
assert len(bases)==47
all_pairs={(s,1<<j) for s in bases for j in range(23)}
named=set(known())&all_pairs
requested={}
paired=set()
for s,r in sorted(all_pairs-named):
    d=s+(q-1)*(((r-s)*pow(q-1,-1,q+1))%(q+1))
    assert norm(d)==(s,r)
    inverse=norm(pow(d,-1,M))
    assert inverse in all_pairs-named
    if (s,r)>inverse:continue
    requested[(s,r)]=(s,r,d,*inverse)
    paired.update([(s,r),inverse])
assert paired|named==all_pairs and (len(all_pairs),len(named),len(requested))==(1081,3,539)
keys="s r d status output x0 x1 x2".split()

def verify(rec):
    s,r,d,st,b,x,y,z=[int(rec[k]) for k in keys]
    assert st==6 and requested[(s,r)][2]==d
    points={w for v in [x,y,z] for w in [v,v^1]}
    assert len(points)==6
    for w in points:
        assert 0<=w<q*q and helpers["power"](w,d)^helpers["power"](w^1,d)==b
    return s,r

def shard(idx,dest):
    group=sorted({s for s,_ in requested})
    assert len(group)==24
    s=group[idx]
    targets={key for key in requested if key[0]==s}
    done={}
    for src in ["witnesses-0.csv","witnesses-1.csv"]:
        with (P/src).open() as f:
            for rec in csv.DictReader(f):
                key=(int(rec["s"]),int(rec["r"]))
                if key in targets:
                    assert verify(rec)==key
                    done[key]=rec
    for key in sorted(targets-done.keys()):
        a,r,d,*_=requested[key]
        found=cubic(a,r,d)
        if found:
            rec=dict(zip(keys,found[:8]))
            assert verify(rec)==key
            done[key]=rec
    dest.mkdir(parents=True,exist_ok=True)
    for budget,target in [(200000,1),(450000,19),(700000,37)]:
        todo=dest/f"inventory-{budget}.tsv"
        todo.write_text("".join(" ".join(map(str,requested[key]))+"\n" for key in sorted(targets-done.keys())))
        if not todo.stat().st_size:break
        stream=dest/f"stream-{budget}.csv"
        with stream.open("w") as f:
            subprocess.run([sys.argv[4],str(todo),str(budget),str(target)],stdout=f,check=True)
        with stream.open() as f:
            for rec in csv.DictReader(f):
                if rec["status"]!="6":continue
                key=verify(rec)
                assert key in targets and key not in done
                done[key]=rec
    with (dest/"witnesses.csv").open("w") as f:
        w=csv.DictWriter(f,fieldnames=keys,extrasaction="ignore");w.writeheader()
        for key,r in sorted(done.items()):w.writerow(r)
    missing=sorted(targets-done.keys())
    out=dict(shard=idx,base=s,witnesses=len(done),missing=missing,targets=len(targets))
    (dest/"result.json").write_text(json.dumps(out,indent=2)+"\n")
    print(json.dumps(out))

def merge(root,dest):
    done={}; missing=set()
    for idx in range(24):
        path=root/f"dyadic-{idx}"
        result=json.loads((path/"result.json").read_text())
        assert result["shard"]==idx
        missing.update(tuple(k) for k in result["missing"])
        with (path/"witnesses.csv").open() as f:
            for row in csv.DictReader(f):
                key=verify(row)
                assert key not in done
                done[key]=row
    assert set(done).isdisjoint(missing) and set(done)|missing==set(requested)
    dest.mkdir(exist_ok=True)
    with (dest/"witnesses.csv").open("w") as f:
        w=csv.DictWriter(f,fieldnames=keys);w.writeheader();w.writerows(done[k] for k in sorted(done))
    out=dict(classes=1081,known=sorted(named),verified_representatives=len(done),missing=sorted(missing),complete=not missing)
    (dest/"result.json").write_text(json.dumps(out,indent=2)+"\n")
    print(json.dumps(out))
if sys.argv[1]=="shard":shard(int(sys.argv[2]),Path(sys.argv[3]))
elif sys.argv[1]=="merge":merge(Path(sys.argv[2]),Path(sys.argv[3]))
else:raise ValueError("Expected shard or merge")
