"""Recompute the updated five-primary tail with outward integer rounding."""
from fractions import Fraction
import json
from pathlib import Path

here = Path(__file__).resolve().parent
scale = 2**72
def ceildiv(a,b):
    return -(-a//b)
def cost(order,p):
    lo,hi=0,16*scale
    while hi-lo>1:
        mid=(lo+hi)//2
        if mid**3 * order**4 >= 864*scale**3: hi=mid
        else: lo=mid
    return min(ceildiv(2*scale,order),max(hi,ceildiv(48*scale,p)))

def peak_charge(order,hit):
    return ceildiv(hit*scale,order**2)
old=json.loads((here.parent/"two-exceptions-five.json").read_text())
new=json.loads((here/"full625.json").read_text())
assert len(new)==18 and len({r["p"] for r in new})==18
known=json.loads((here/"known-fields.json").read_text())
extra=json.loads((here/"cert-rows.json").read_text())
assert {(r["D"],r["p"]) for r in new}==({(r["D"],r["p"]) for r in known}|{(r["D"],r["prime"]) for r in extra})
old4=0
for row in old["prefixes"]:
    if row["Q"]==625:
        old4+=min(cost(625,int(row["p"])),peak_charge(625,row["peak"]))
for entry in old["extension"]:
    if int(entry["Q"])==625:
        for trace in entry["trace"]:
            assert not trace["accepted"]
            old4+=trace["new_quota"]*cost(625,entry["B"]+1)
new4=0
for item in new:
    for mat in (item["absolute"],item["conditional"]):
        assert mat["D"]==item["D"] and mat["p"]==item["p"]
        assert mat["maximum"]==max(max(row) for row in mat["peaks"])
    new4+=peak_charge(625,item["absolute"]["maximum"])
conditional=[]
for a in range(30):
    for b in range(30):
        conditional.append(sum(r["conditional"]["peaks"][r["conditional"]["ordinary"][a]][r["conditional"]["squares"][b]] for r in new))
lines=(here/"prime3125-results.txt").read_text().splitlines()
old5={r["p"]:r for r in old["prefixes"] if r["Q"]==3125}
assert len(lines)==len(old5)==14
seen=set()
gain5=0
for line in lines:
    prefix,table=line.split(" P ")
    D,p=prefix.split(" X ")[0].split()
    row=old5[p]
    assert int(D)==row["D"] and p not in seen
    seen.add(p)
    prev=min(cost(3125,int(p)),peak_charge(3125,row["peak"]))
    updated=min(prev,peak_charge(3125,max(map(int,table.split()))))
    gain5+=prev-updated
survive=int(old["survive"])+old4-new4+gain5
assert survive*5>scale and max(conditional)<=42
result={"scale":scale,"old_survival":int(old["survive"]),"removed_order625_charge":old4,"new_order625_charge":new4,"order3125_gain":gain5,"survive":survive,"five_times_survival_minus_scale":survive*5-scale,"max_conditional_625":max(conditional),"min_conditional_625":min(conditional),"outside_any_five_coarse_cells":str(Fraction(survive,scale)-Fraction(1,5)),"periods":[[r["D"],r["p"],r["absolute"]["maximum"],r["conditional"]["maximum"]] for r in new]}
print(json.dumps(result,indent=2))
