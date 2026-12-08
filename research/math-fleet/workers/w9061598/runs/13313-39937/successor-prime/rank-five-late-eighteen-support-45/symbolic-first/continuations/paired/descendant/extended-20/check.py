"""Compare the historical native control and cover disjoint CRT slot ranges."""
import concurrent.futures
import json
import pathlib
import subprocess
import sys

exe, plan_path, out_path, part_text = sys.argv[1:]
plan = json.loads(pathlib.Path(plan_path).read_text())
out = pathlib.Path(out_path)
out.mkdir(parents=True, exist_ok=True)
def scan(first,last,lo,hi,name):
    target=out/name
    with target.open("w") as handle:
        subprocess.run([exe,str(first),str(last),str(lo),str(hi)],stdout=handle,check=True)
    row=json.loads(target.read_text())
    assert row["divisors"]==[] and row["firstA"]==first and row["lastA"]==last
    assert int(row["low"])==lo and int(row["high"])==hi
    assert row["divisions"]==row["after"][-1]
    assert row["merged"]>=row["after"][0]>=row["after"][1]>=row["after"][2]
    print("verified",first,last,lo,hi,row["merged"],row["divisions"],flush=True)
    return row

expected=plan["directFixture"]
actual=scan(expected["firstA"],expected["lastA"],expected["firstK"],expected["lastK"],"control.json")
assert all(expected[k]==actual[k] for k in ("merged","divisions","after","divisors"))
part=int(part_text)
assert 0<=part<4
count=4303530
first=count*part//4
last=count*(part+1)//4
lo=int(plan["initialCheckpoint"])+1
hi=int(plan["lastFresh"])
jobs=[(k,min(last,k+65536)) for k in range(first,last,65536)]
def run(pair):
    a,b=pair
    return scan(a,b,lo,hi,f"slot-{a}-{b}.json")
with concurrent.futures.ThreadPoolExecutor(max_workers=2) as executor:
    rows=list(executor.map(run,jobs))
assert rows[0]["firstA"]==first and rows[-1]["lastA"]==last
assert all(r["lastA"]==s["firstA"] for r,s in zip(rows,rows[1:]))
summary={"part":part,"firstA":first,"lastA":last,"low":lo,"high":hi,"merged":sum(r["merged"] for r in rows),
         "divisions":sum(r["divisions"] for r in rows),"divisors":[],"control":actual}
(out/"complete.json").write_text(json.dumps(summary,indent=2)+"\n")
print("complete",json.dumps(summary),flush=True)
