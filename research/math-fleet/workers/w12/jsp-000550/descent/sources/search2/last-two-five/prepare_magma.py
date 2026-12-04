"""Prepare the actual integral genus-two model with small rational control points."""
from math import gcd,isqrt
from pathlib import Path
here=Path(__file__).resolve().parent
for a,b,key in [(3,4,"43"),(1,3,"3")]:
 pts=[]
 for v in range(1,65):
  for u in range(-80,81):
   if gcd(u,v)!=1:continue
   z2=9*a*a*u**6+16*a*b*u**5*v-50*a*b*u**3*v**3+16*a*b*u*v**5+9*b*b*v**6
   if z2<0:continue
   z=isqrt(z2)
   if z*z==z2:pts.append([u,z,v])
 wanted=[(-1,1),(1,1),(-2,1),(2,1)]
 keymap={tuple(x):i for i,x in enumerate(wanted)}
 pts.sort(key=lambda s:(keymap.get((s[0],s[2]),10),s[2],abs(s[0]),s[0]))
 f=f"""Q:=Rationals(); R<t>:=PolynomialRing(Q); a:={a}; b:={b}; r:=Q!b/a;
f:=9*a^2*t^6+16*a*b*t^5-50*a*b*t^3+16*a*b*t+9*b^2;
C:=HyperellipticCurve(f); J:=Jacobian(C); O:=C![1,3*a,0]; Om:=C![1,-3*a,0];
pts:={pts}; G:=[(C!P)-O : P in pts]; Append(~G,Om-O);
AR:=C![b,5*(a*b^3-b*a^3),a]; Tr:=3*(Om-O)-(AR-O);
assert 25*(a*t^3-b)^2-f eq 16*(a*t^5-b)*(a*t-b);
print "MODEL",a,b,"POINTS",pts,"HEIGHT",HeightConstant(J);
A,phi,finite,complete:=MordellWeilGroup(J);
print "GROUP",Invariants(A),"FLAGS",finite,complete;
print "BASIS", [phi(A.i):i in [1..Ngens(A)]];
if complete then
 vs:=[g @@ phi:g in G]; print "COORDS",[Eltseq(v):v in vs];
 print "INDEX", Index(A,sub<A|vs>); print "TRACE", Eltseq(Tr @@ phi);
end if;
"""
 (here/f'basis{key}.m').write_text(f)
 print(a,b,len(pts),pts[:5])
