"""Exact seed intersection and four radial moment checks for a regular pentagon."""
from pathlib import Path
import json,sys
import sympy as s
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'minkowski_pentagons'))
import pentagon_strata as K
u,v=s.symbols('u v',real=True);c=u-v;d=u+v;R=u-2-v/5;S=u-2+v/5
m=[lambda r:5*(r+1),lambda r:5*(r*r+4*r+1),lambda r:5*(r**3+9*r*r+9*r+1),lambda r:5*(r**4+16*r**3+36*r*r+16*r+1)]
res=[s.factor((P(S)-P(R)-(d**k-c**k))/(2*v)) for k,P in enumerate(m,1)]
assert res[:2]==[0,0] and s.simplify(res[2]-(3*(50*u-8*v*v-125)/25))==0
vsq=s.solve(res[2],v**2)[0];assert s.expand(res[3].subs(v**2,vsq))==27-10*u
U=K.U
for j,anchors in ((1,(0,3)),(2,(1,2))):
    v0=K.zsub(U[j],U[j+1]);q=(K.add(K.ONE,v0[0]),v0[1]);h,k=anchors
    assert K.zdet(K.zsub(q,U[h]),K.zsub(U[k],U[h]))==K.Z
    assert K.znorm(K.zsub(q,U[0]))==K.znorm(K.zsub(U[1],U[0]));assert K.znorm(K.zsub(q,U[j]))==K.znorm(K.zsub(U[2],U[0]))
if __name__=='__main__':print(json.dumps({'two_old_remaining_reflections_seed_lines':[[0,3],[1,2]],'replacement_mean':'27/10','replacement_halfdifference_squared':'5/4','old_chords':'(5±sqrt(5))/2','swapped_values':'27/10±sqrt(5)/2'}))
