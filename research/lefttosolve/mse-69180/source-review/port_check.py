"""Identify each source solid connector face occupied by each oriented strut."""
import json,itertools,sys
from fractions import Fraction as F
from pathlib import Path
BASE=Path(__file__).resolve().parent
Z=(F(0),F(0)); O=(F(1),F(0))
def add(x,y):return x[0]+y[0],x[1]+y[1]
def neg(x):return -x[0],-x[1]
def sub(x,y):return add(x,neg(y))
def mul(x,y):return x[0]*y[0]+x[1]*y[1],x[0]*y[1]+x[1]*y[0]+x[1]*y[1]
def div(x,y):
 a,b=y;n=a*a+a*b-b*b;return mul(x,((a+b)/n,-b/n))
def sgn(x):
 a,b=x;m=2*a+b
 if m*b>=0:return (m+b>0)-(m+b<0)
 return ((m>0)-(m<0))*((m*m>5*b*b)-(m*m<5*b*b))
def vraw(v):return tuple(tuple(map(F,x)) for x in v)
def vneg(v):return tuple(map(neg,v))
def diff(u,v):return tuple(map(sub,u,v))
def dot(u,v):return tuple(map(sum,zip(*map(mul,u,v))))
def rotate(m,v):return tuple(dot(row,v) for row in m)
def key(v):
 a=next(n for n in v if n!=Z);return (sgn(a),tuple(div(n,a) for n in v))
def generate():
 sym=json.load(open(BASE/'golden-icosahedral-symmetry.json')); raw=json.load(open(BASE/'solid-connectors-shapes.json'));mats=[tuple(map(vraw,m)) for m in sym['symmetry']['matrices']]; conn=list(map(vraw,raw['connectorShape']['vertices']));vindex={v:i for i,v in enumerate(conn)};face_ids={frozenset(f):i for i,f in enumerate(raw['connectorShape']['polygons'])}; rays={};meshes={}
 for c,g in raw['strutGeometries'].items():
  if c=='brown':continue
  p=vraw(g['prototypeVector']);vs=list(map(vraw,g['vertices'])); used={i for f in g['polygons'] for i in f};ts=[1 if i in g['fullScaleVertices'] else .5 if i in g['halfScaleVertices'] else 0 for i in range(len(vs))];cap=[[i for i in used if ts[i]==t and vs[i] in vindex] for t in (0,1)]
  for mi,m in enumerate(mats):
   d=rotate(m,p)
   for t,ray in enumerate((d,vneg(d))):
    k=key(ray);ids=frozenset(vindex[rotate(m,vs[i])] for i in cap[t]);fid=face_ids[ids]
    if k in rays: assert rays[k]==(c,fid),(c,fid,rays[k])
    rays[k]=c,fid;meshes.setdefault(k,[]).append((c,mi,t))
 return rays,meshes
if __name__=='__main__':
 rays,_=generate();w=json.load(open(sys.argv[1]));vert={v['id']:vraw(v['point']) for v in w['vertices']};ports={};dups=[]
 for i,(a,b) in enumerate(w['edges']):
  for u,v in ((a,b),(b,a)):
   f=rays[key(diff(vert[v],vert[u]))];d=ports.setdefault(u,{});e={'neighbor':v,'edge':i,'family':f[0]};other=d.setdefault(f[1],[])
   for o in other:dups.append({'node':u,'socket':f[1],'first':o,'second':e})
   other.append(e)
 print('verified oriented named rays',len(rays),'duplicate sockets',len(dups),'affected vertices',len({j['node'] for j in dups})); print(dups[:6]);out={'duplicate_socket_pairs':dups,'node_ports':ports};(BASE/'candidate-ports.json').write_text(json.dumps(out,indent=1))
