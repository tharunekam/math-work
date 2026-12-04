"""Join the global sign, all seven residue points, and both independent primary group coordinates."""
import json
from pathlib import Path
P=Path(__file__).resolve().parent;R=P.parents[1];B=R/'general/ratio2/twist7-certificate';raw=(B/'replay.py').read_text();ns={}
exec(raw[raw.index('class Group:'):raw.index('def parse_rationals')],ns);Group=ns['Group']
d=json.loads((B/'final.json').read_text());initial=[(tuple(v),tuple(w))for v,w in d['survivors']];live={(i,v,w) for i in [1,-1] for v,w in initial};actual=set([1,-1]);counts=[];stats=[]
for p,degree,num,pts in json.loads((P/'oriented.json').read_text()):
 old=dict(next(row[3]for row in d['good_flags'] if row[0]==p))[13975888]
 assert sorted({v for v,z in pts})==old
 ctrl=(8*pow(7,-1,p)%p,-822*pow(343,-1,p)%p);iok={i for i in [1,-1] if (ctrl[0],i*ctrl[1]%p) in set(map(tuple,pts))}
 actual&=iok;assert actual,(p,iok)
 vals={}
 for q,mod,k in [(2,8,0),(3,3,1)]:
  n,co,orders,rels,gs,points=d['groups'][str(p)][str(q)];G=Group(orders,rels);rep=G.quotient(mod);im=G.images(gs,rep,[pair[k]for pair in initial]);L={(t,z):rep[j]for t,z,j in points};vals[k]=(im,L)
 (m2,L2),(m3,L3)=vals[0],vals[1];passing=set();nr=[]
 for sign in [1,-1]:
  rows={(t,z*sign%p) for t,z in pts}&set(L2)&set(L3);opts={(L2[k],L3[k])for k in rows};nr.append(len(rows))
  for a,v,w in live:
   if a==sign and (m2[v],m3[w]) in opts:passing.add((a,v,w))
 live=passing;assert any((a,tuple(d['overlap'][0][0]),tuple(d['overlap'][0][1])) in live for a in actual)
 stats.append([p,len(pts),len(old),nr,sorted(iok)]);counts.append([p,len(live)])
print(json.dumps(dict(survivors=sorted(live),positive_control_global_signs=sorted(actual),counts=counts,stats=stats,original_solved=False),indent=2))
