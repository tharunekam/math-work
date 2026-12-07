"""Reconcile the primary order-53 calculations. The normal JS entry recomputes every bound."""
import json
import sys
from fractions import Fraction
from pathlib import Path

folder = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).parent / "first-53-data"
def data(name):
    return json.loads((folder / (name + ".json")).read_text())
n, goal, upper = 53, 1193141364729, 617928
assert data("calibration")["orders"]==[n,n] and data("calibration")["normalized"][0][:3]==[n,"1193141363147",str(goal)]
assert data("kernel-range")["raw"] == data("domain")["rawUpper"] == [478,504,686,882]
rows=[]
low=data("primary-low")
for L in range(2,44,2):
    [[order,energy,slack,location]]=low["coarse"][str(L)]
    assert order==n and energy==L and slack>0 and len(location)==4
    rows.append([L,"local",slack])
def local(x,L):
    assert x["n"]==n and x["L"]==L and x["audit"]
    assert [e[0] for e in x["audit"]]==sorted({e[0] for e in x["audit"]})
    assert all(e["k"] in {a[0] for a in x["audit"] if a[5]<=1} for e in x["failures"])
    return x
for L in range(44,56,2):
    v=local(low["local"][str(L)]["out"] if L<=50 else low["dense52" if L==52 else "past54"]["v"],L)
    margin=min(a[5] for a in v["audit"]);assert not v["failures"] and margin>0
    rows.append([L,"priced local",margin])

independent=data("thresholds-independent")
for L in range(56,72,2):
    v=local(data("priced-local-"+str(L)),L);cuts=data("cuts-"+str(L))
    assert cuts==independent[str(L)] and v["failures"]
    pos=min(f["rawMinimum"] for f in v["failures"]);used=0
    for lo,hi,b,g,cap,joint,resolved in cuts:
        assert lo==pos and lo<hi and 0<cap<8000000 and 0<joint<8000000
        eligible=[f for f in v["failures"] if f["rawMinimum"]<=hi]
        assert b==max(f["baseMinimum"] for f in eligible)+1 and g==max(f["gainMinimum"] for f in eligible)+1
        pos=hi;used+=int(not resolved)
    assert pos==upper
    en=data("independent-enum-"+str(L));t=data("tangents-"+str(L));assert en["n"]==t["n"]==n and en["L"]==t["L"]==L
    cxx=(folder/("enum-"+str(L)+".log")).read_text().split()
    assert cxx==["summary",str(en["visits"]),str(en["leaves"]),"0",str(en["directions"]),str(en["cells"])]
    assert used==en["cells"] and t["remaining"]==0 and en["leaves"]==t["certified"]==t["leaves"]
    vals=(folder/("enum-"+str(L)+".out")).read_text().splitlines();assert len(vals)==en["leaves"]
    previous=set()
    for line in vals:
        a,bitset=line.split();assert 0<int(bitset)<1<<used and a not in previous;previous.add(a)
        f=list(range(n))
        for s in a.rstrip(",").split(","):
            i,j=map(int,s.split(":"));assert 0<i<n and 0<j<n and i!=j;f[i]=j
        assert sorted(f)==list(range(n)) and sum((i-j)**2 for i,j in enumerate(f))==L
    planes=t["planes"];assert sum(k for _,k,_ in planes)==len(vals) and len({i for i,_,_ in planes})==len(planes)
    assert all(0<=i<len(vals) and k>0 and v>0 for i,k,v in planes) and t["minimumBillionths"]==min(v for _,_,v in planes)
    rows.append([L,"enumeration and tangents",used,en["directions"],en["visits"],len(vals),len(planes),t["minimumBillionths"]])
for L in [72,74]:
    v=local(data("local-72-74")["local-"+str(L)],L);j=data("joint-"+str(L))
    assert j["n"]==n and j["L"]==L and j["accepted"] and int(j["natural"])==goal
    pos=j["start"];assert pos==min(f["rawMinimum"] for f in v["failures"])
    bounds=[]
    for a in j["cells"]:
        assert a[0]==pos and a[1]>=pos;pos=a[1]
        if a[2]=="empty": continue
        assert a[2]=="proved" and a[4]*100000>goal;bounds.append(a[4])
    assert pos==j["max"]==upper
    rows.append([L,"conditional direct",min(bounds)])
high=data("primary-high")
for L in range(76,152,2):
    v=high[str(L)]["out"];assert v["N"]==n and v["L"]==L and v["joined"] and v["minRaw"]==0 and int(v["upper"])==goal
    pos=0;bounds=[]
    for a,b,val,degree,ok in v["cells"]:
        assert a==pos and b>=pos and ok and val*100000>goal;pos=b;bounds.append(val)
    assert pos==upper
    rows.append([L,"direct with primitive prices" if L<=138 else "direct",min(bounds)])
ref,cap=data("reflected"),data("capacity")
assert ref["orders"]==cap["orders"]==[n,n] and ref["interval"]==[".054",".126"] and cap["staticFrom"]==".126"
pos=54
for hi,lo,base,gain,lower in ref["rows"]:
    assert lo==pos;pos=hi
    x=Fraction(lo*(256*int(gain)-10**7),256*10**10);assert x>0
    t=s=Fraction(1)
    for j in range(1,9): t*=x/j;s+=t
    assert int(int(base)*s)==int(lower)>goal
assert pos==126 and Fraction(152,n*n)>Fraction(54,1000)
assert [r[0] for r in rows]==list(range(2,152,2))
print(json.dumps(dict(order=n,naturalUpper=str(goal),energies=rows,continuous=ref["interval"],staticFrom=cap["staticFrom"]),indent=2))
