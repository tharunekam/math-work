"""Check cap coplanarity, connector shape convex hull, and every outward neck offset."""
import json
from port_check import *
from mesh_bounds import top,bot,j

def cross(a,b):return tuple(sub(mul(a[(i+1)%3],b[(i+2)%3]),mul(a[(i+2)%3],b[(i+1)%3])) for i in range(3))
raw=json.load(open(BASE/'solid-connectors-shapes.json')); verts=list(map(vraw,raw['connectorShape']['vertices']));faces=raw['connectorShape']['polygons'];support={}
for face in faces:
 a,b,c=(verts[i] for i in face[:3]);n=cross(diff(b,a),diff(c,a));h=dot(n,a)
 if sgn(h)<0:n=vneg(n);h=neg(h)
 assert sgn(h)>0 and all(sgn(sub(dot(n,v),h))<=0 for v in verts)
 assert {i for i,v in enumerate(verts) if dot(n,v)==h}==set(face)
 support[frozenset(verts[i] for i in face)]=(n,h)
mesh={}
for name,g in raw['strutGeometries'].items():
 if name=='brown':continue
 p=vraw(g['prototypeVector']);p2=dot(p,p);vs=list(map(vraw,g['vertices']));used={i for f in g['polygons'] for i in f};ts={i:F(1) if i in g['fullScaleVertices'] else F(1,2) if i in g['halfScaleVertices'] else F(0) for i in used};limits=[]
 for end,out in enumerate((p,vneg(p))):
  ss={i:1-ts[i] if end else ts[i] for i in used};cap={vs[i] for i in used if ss[i]==0 and vs[i] in verts};n,h=support[frozenset(cap)];slope=dot(n,out);assert sgn(slope)>0
  for i in used:
   gap=sub(h,dot(n,vs[i]));t=ss[i]
   if t==0:assert sgn(gap)<=0 and (gap==Z)==(vs[i] in cap)
   else:limits.append(div(gap,mul((t,F(0)),slope)))
 lm=top(limits+[Z]);length2=mul(p2,mul(lm,lm));mesh[name]={'minimumStrictPrototypeMultiplier':j(lm),'minimumPhysicalLengthSquared':j(length2)}
result=top([tuple(map(F,o['minimumPhysicalLengthSquared'])) for o in mesh.values()]);print('all occupied vertices are in outward supporting halfspace, equality only on cap, whenever length² >',j(result)); assert sgn(sub((F(25),F(0)),result))>0;(BASE/'neck-bounds.json').write_text(json.dumps(mesh,indent=1)+'\n')
