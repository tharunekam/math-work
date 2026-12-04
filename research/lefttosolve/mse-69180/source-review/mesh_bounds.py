"""Golden-field bounds for every published named solid strut/connector vertex."""
import json
from port_check import BASE,F,Z,O,add,sub,mul,div,sgn,vraw,dot
from functools import cmp_to_key

def compare(a,b):return sgn(sub(a,b))
def top(a):return max(a,key=cmp_to_key(compare))
def bot(a):return min(a,key=cmp_to_key(compare))
def j(x):return list(map(str,x))
raw=json.load(open(BASE/'solid-connectors-shapes.json'));bounds={}; allrad=[];offset=[]
for name,g in raw['strutGeometries'].items():
 if name=='brown':continue
 p=vraw(g['prototypeVector']);p2=dot(p,p);r=[];s=[];end=[[],[]];axials=[]
 for i in {i for f in g['polygons'] for i in f}:
  v=vraw(g['vertices'][i]);q=dot(v,p);rawnorm=dot(v,v);q2=div(mul(q,q),p2);s.append(rawnorm);r.append(sub(rawnorm,q2));axials.append(q2)
  if i in g['fullScaleVertices']:assert sgn(q)<0;end[1].append(q2)
  elif i not in g['halfScaleVertices']:assert sgn(q)>0;end[0].append(q2)
 m=top(r);allrad.append(m);offset.append(top(s));bounds[name]={'radiusSquared':j(m),'maxRawOffsetSquared':j(top(s)),'maxAxialOffsetSquared':j(top(axials)),'minNearAxialDepthSquared':j(bot(end[0])),'minFarAxialDepthSquared':j(bot(end[1]))}
conn=[vraw(v) for v in raw['connectorShape']['vertices']];rr={dot(v,v) for v in conn};assert len(rr)==1;nr=rr.pop();assert nr==(F(11,4),-F(1));rad=top(allrad);maxoff=top(offset);assert sgn(sub((F(25,64),F(0)),rad))>0 and sgn(sub((F(25,4),F(0)),maxoff))>0
assert min(sgn(sub(bot([tuple(map(F,bounds[k]['minNearAxialDepthSquared'])),tuple(map(F,bounds[k]['minFarAxialDepthSquared']))]),(F(17,20)**2,F(0)))) for k in bounds)>0
out={'lengthUnit':'2018 maintenance export, each scalar is a + b phi','connectorCircumradiusSquared':j(nr),'strutTransverseRadiusSquaredMaximum':j(rad),'rawOffsetSquaredMaximum':j(maxoff),'radiusRationalUpper':'5/8','perFamily':bounds};(BASE/'mesh-bounds.json').write_text(json.dumps(out,indent=1)+'\n');print(out['connectorCircumradiusSquared'],out['strutTransverseRadiusSquaredMaximum'],out['rawOffsetSquaredMaximum'])
