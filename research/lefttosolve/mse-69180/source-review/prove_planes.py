"""Construct and verify exact separating planes for every certified incident pair."""
import argparse,itertools,json
from pathlib import Path
import numpy as np
from incident_clearance import load_mesh,pair_lp,numerical,nums,plus,scale
from port_check import BASE,F,Z,O,add,neg,sub,mul,div,sgn,vraw,vneg,diff,dot,rotate,key

def exact_plane(aa,bb,suggestion):
 rows=[(*v,O) for v,_ in aa+bb]; nn=np.array(suggestion,dtype=float); maximum=np.max(np.abs(nn)); nn=nn/maximum; A=np.array([nums(v) for v in rows]); zero=[j for j,(v,cap) in enumerate(aa+bb) if cap and abs(A[j]@nn)<1e-9]; piv=[]; rr=[]
 for j in zero:
  row=list(rows[j]);
  for pi,base in zip(piv,rr):
   c=row[pi];row=[sub(x,mul(c,y)) for x,y in zip(row,base)]
  maybe=[t for t,x in enumerate(row) if x!=Z]
  if not maybe:continue
  pi=max(maybe,key=lambda t:abs(numerical(row[t])));inv=div(O,row[pi]);row=[mul(inv,x) for x in row];piv.append(pi);rr.append(row)
 p=[(F(float(n)).limit_denominator(100000000),F(0)) for n in nn]
 for pi,base in reversed(list(zip(piv,rr))):p[pi]=Z;p[pi]=neg(dot(p,base))
 for j,(v,cap) in enumerate(aa+bb):
  sign=sgn(dot(rows[j],p))*(1 if j<len(aa) else -1)
  if sign<0 or (not cap and sign==0):return None
 return [[str(a),str(b)] for a,b in p]

def run(file,k,output):
 w=json.load(open(file));vs={v['id']:vraw(v['point']) for v in w['vertices']}; meshes=load_mesh();factor=O
 for _ in range(k):factor=mul(factor,(F(0),F(1)))
 stars={}
 for edge,(a,b) in enumerate(w['edges']):
  for o,n in ((a,b),(b,a)):
   d=scale(factor,diff(vs[n],vs[o])); aa=tuple(sorted((plus(v,scale((t,F(0)),d)),cap) for v,t,cap in meshes[key(d)]));stars.setdefault(o,[]).append((edge,aa))
 cert=[];bad=[];roundfail=[]
 for node,rows in stars.items():
  for (i,aa),(j,bb) in itertools.combinations(rows,2):
   result,_,_=pair_lp(aa,bb)
   if not result.success:bad.append([node,i,j]);continue
   p=exact_plane(aa,bb,result.x)
   if p is None:roundfail.append([node,i,j]);continue
   cert.append({'node':node,'edges':[i,j],'plane':p})
 Path(output).write_text(json.dumps({'phiPower':k,'exactVerified':len(cert),'noPlaneFound':bad,'rationalizationFailures':roundfail,'certificates':cert},separators=(',',':'))+'\n');print('verified',len(cert),'no plane',len(bad),'rounding misses',len(roundfail),flush=True)
if __name__=='__main__':
 p=argparse.ArgumentParser();p.add_argument('candidate');p.add_argument('power',type=int);p.add_argument('output');a=p.parse_args();run(a.candidate,a.power,a.output)
