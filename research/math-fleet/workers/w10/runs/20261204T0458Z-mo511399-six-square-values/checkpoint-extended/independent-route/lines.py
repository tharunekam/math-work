from family_structure import *
R=plus(plus(P,Q),T)
m=S.factor(-(Q[1]+(t+1)*(b*t+1))/(U-t))
print('slope_known',m,flush=True)
# Flipping the slope modulo b leaves only one new bounded-degree slope up to sign.
r=S.factor(S.solve(b,U)[0]); flip=S.factor(m-2*c*m.subs(U,r)/c.subs(U,r))
for mf in [flip,-flip]:
 sm=S.factor((mf*mf-A)/D-R[0]);pr=S.factor(((R[1]-mf*R[0])**2-1)/(D*R[0]));disc=S.factor(sm*sm-4*pr)
 print('slope',S.factor(mf),'sum',sm,'prod',pr,'disc',disc,flush=True)
