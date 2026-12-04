"""Independent exact audit of the 16 archived base traces; no solver."""
from fractions import Fraction as F
import hashlib,json,math
from pathlib import Path
N=[2360,2416,2528,4801,4739,4615,9230,9244,25095,34104,19136,37895,26680,37312,38144,27136]
V=range(16);ALL=65535
members=lambda m:[i for i in V if m>>i&1]
inds=[s for s in range(65536) if all(not(s&N[i]) for i in members(s))]
def replay(t):
  events=[];seed=set(map(tuple,t["cuts"]))
  for e in t["events"]:
    for x in e.get("genuinely_violated",[]):seed.remove(tuple(x))
  assert len(seed)==t["seed_rows"]
  for e in t["events"]:
    if "weights" not in e: continue
    w=list(map(F,e["weights"]));D=math.lcm(2,*[x.denominator for x in w]);a=[int(x*D) for x in w]
    m=[0]*65536;ee=[0]*65536
    for x in range(1,65536):
      bit=x&-x;j=bit.bit_length()-1;y=x^bit
      m[x]=m[y]+a[j];ee[x]=ee[y]+2*a[j]*m[y&N[j]]
    assert all(x>=0 for x in a) and sum(a)==D
    assert all(a[x]+a[y]>0 for x,y in [(8,9),(11,12),(9,14),(12,15)])
    assert m[255]*2<=D and m[38144]<=m[27136]
    assert 25*ee[ALL]>4*D*D and 5*max(m[s] for s in inds)<2*D
    assert m[N[t["maximum_degree_vertex"]]]==max(m[x] for x in N)
    def energy(I,j,k):
      r=D-2*m[I]
      assert not I>>j&1
      if not 0<=r<=2*a[j]:return None
      q=ee[I]+r*m[I&N[j]]
      J=ALL^I^(1<<j)
      return q if k=="ordinary" else q+ee[J]+(2*a[j]-r)*m[J&N[j]]
    for kind,I,j in seed:
      q=energy(I,j,kind)
      assert q is None or 25*q>(1 if kind=="ordinary" else 2)*D*D
    mins={"ordinary":None,"paired":None};feasible=0
    for I in range(65536):
      r=D-2*m[I]
      if r<0:continue
      for j in members(ALL^I):
        if r>2*a[j]:continue
        feasible+=1
        for kind in mins:
          q=energy(I,j,kind)
          if mins[kind] is None or q<mins[kind][0]:mins[kind]=(q,I,j)
    assert e["feasible_masks"]==feasible
    for kind in mins:
      s=e[kind]
      assert energy(s["mask"],s["pivot"],kind)==mins[kind][0]
      assert F(mins[kind][0],D*D)==F(s["energy"])
    for kind,I,j in e["genuinely_violated"]:
      assert 25*energy(I,j,kind)<=(1 if kind=="ordinary" else 2)*D*D
      seed.add((kind,I,j))
    events.append({"round":e["round"],"denominator":D,"heavy_vertex":max(a)*5>=D,"ordinary":e["ordinary"],"paired":e["paired"],"feasible":feasible})
  assert seed==set(map(tuple,t["cuts"]))
  return {"lead":t["maximum_degree_vertex"],"terminal":t["terminal"],"models":events}
if __name__=="__main__":
  import argparse
  p=argparse.ArgumentParser();p.add_argument("traces");p.add_argument("receipt");a=p.parse_args();b=Path(a.traces).read_bytes();ts=json.loads(b)
  r={"source_run":47314832607,"source_commit":"abacca00b2f4c8c1d2f4db4eb7acd189269f54f6","traces_sha256":hashlib.sha256(b).hexdigest(),"scope":"Independent integer enumeration of all feasible masks at every rational model in the archived sixteen base stages.","rows":[replay(t) for t in ts],"target_verified":False}
  r["models"]=sum(len(t["models"]) for t in r["rows"]);r["heavy_models"]=sum(e["heavy_vertex"] for t in r["rows"] for e in t["models"]);r["distinct_cuts"]=len({tuple(c) for t in ts for c in t["cuts"]})
  Path(a.receipt).write_text(json.dumps(r,indent=2)+"\n");print(json.dumps({k:r[k] for k in ["models","heavy_models","distinct_cuts","target_verified"]}))
