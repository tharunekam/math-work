from known_sections import *
H,z,v=candidates(1,7)
for m in [(0,1,2),(0,0,3),(0,3,3),(1,1,2),(1,2,2)]:
 print('working',m,flush=True)
 f=s.factor(residual(H,z,v,m))
 fs=s.factor_list(s.fraction(f)[0])[1]
 for a,e in fs:
  if s.degree(a,t)>0:
   print('factor',s.degree(a,t),s.degree(a,u),e,flush=True)
   if s.degree(a,t)==2:
    print('discrim',s.factor(s.discriminant(a,t)),flush=True)
    print('coeff',s.factor(s.Poly(a,t).LC()),flush=True)
