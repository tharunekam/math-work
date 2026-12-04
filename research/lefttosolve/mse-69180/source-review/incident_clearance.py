"""Convex-hull separating planes for published strut meshes in one complete candidate.
A strict constraint on vertices outside the start cap certifies disjointness beyond the connector.
"""
import argparse,itertools,json
from pathlib import Path
import numpy as np
from scipy.optimize import linprog
from port_check import BASE, F, Z, O, add,neg,sub,mul,div,sgn,vraw,vneg,diff,dot,rotate,key,generate

def numerical(x):return float(x[0])+float(x[1])*((1+5**.5)/2)
def nums(v):return list(map(numerical,v))
def plus(u,v):return tuple(map(add,u,v))
def scale(a,v):return tuple(mul(a,p) for p in v)
def load_mesh():
 sy=json.load(open(BASE/'golden-icosahedral-symmetry.json')); raw=json.load(open(BASE/'solid-connectors-shapes.json')); mats=[tuple(map(vraw,m)) for m in sy['symmetry']['matrices']];conn=set(map(vraw,raw['connectorShape']['vertices']));z={}
 for c,g in raw['strutGeometries'].items():
  if c=='brown':continue
  used={i for face in g['polygons'] for i in face}; vs=list(map(vraw,g['vertices']));p=vraw(g['prototypeVector']);ts={i:(F(1) if i in g['fullScaleVertices'] else F(1,2) if i in g['halfScaleVertices'] else F(0)) for i in used}
  # A negative symmetry matrix is central inversion of the rotated prototype.
  # Vertex/translation pairs are exactly invariant under endpoint reversal.
  marked={(vs[i],ts[i]) for i in used}
  assert {(vneg(v),1-t) for v,t in marked}==marked
  for m in mats:
   d=rotate(m,p); offsets={i:rotate(m,vs[i]) for i in used}
   for end,out in enumerate((d,vneg(d))):
    group=z.setdefault(key(out),set())
    for i in used:
     t=1-ts[i] if end else ts[i]
     group.add((offsets[i],t,t==0 and vs[i] in conn))
 return z

def pair_lp(aa,bb):
 coords=np.array([nums(o) for o,q in aa+bb]); c=np.ones((len(coords),4));c[:,:3]=coords;c[:len(aa)]*=-1
 # Certificate p(x) >= 0 on A, <= 0 on B, strictly except for its own socket cap
 b=np.array([-int(not cap) for o,cap in aa+bb]);res=linprog(np.zeros(4),A_ub=c,b_ub=b,bounds=[(None,None)]*4,method='highs');return res,c,b

def main(inp,k,out):
 w=json.load(open(inp)); vs={v['id']:vraw(v['point']) for v in w['vertices']}; edges=w['edges']; allmesh=load_mesh();pow=O
 for _ in range(k):pow=mul(pow,(F(0),F(1)))
 stars={};cache={}
 for e,(a,b) in enumerate(edges):
  for o,n in ((a,b),(b,a)):
   d=scale(pow,diff(vs[n],vs[o]));features=tuple(sorted((plus(v,scale((t,F(0)),d)),cap) for v,t,cap in allmesh[key(d)]));stars.setdefault(o,[]).append((e,features))
 certs=[];bad=[]
 for node,rows in stars.items():
  for (a,aa),(b,bb) in itertools.combinations(rows,2):
   res,c,rhs=pair_lp(aa,bb)
   if not res.success:bad.append({'node':node,'edges':[a,b]});continue
   certs.append({'node':node,'edges':[a,b],'approxPlane':res.x.tolist()})
 Path(out).write_text(json.dumps({'phiPower':k,'infeasible':bad,'approxCertificates':certs},indent=1));print('phi power',k,'sufficient plane found',len(certs),'infeasible',len(bad),'first',bad[:6],flush=True)
if __name__=='__main__':
 p=argparse.ArgumentParser();p.add_argument('candidate');p.add_argument('k',type=int);p.add_argument('output');a=p.parse_args();main(a.candidate,a.k,a.output)
