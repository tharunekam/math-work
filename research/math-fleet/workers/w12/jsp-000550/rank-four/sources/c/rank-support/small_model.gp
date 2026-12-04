\\ Load the norm field, its elliptic curve and rank43/saturate.gp.
min43=ellminimalmodel(E43,&cmin43);
v43=nfbasistoalg(bn,[-736,43,-439,-236,504,114]~);
if(nfeltnorm(bn,v43)!=5,error("incorrect scaling norm"));
cs43=[1/v43,0,0,0]; scaled43=ellchangecurve(min43,cs43);
canon43(z,d)=nfbasistoalg(bn,apply(a->a%d,nfalgtobasis(bn,z)));
s43=(canon43(scaled43.a1,2)-scaled43.a1)/2;
aux43=scaled43.a2-s43*(scaled43.a1+s43);
r43=(canon43(aux43,3)-aux43)/3;
aux43=scaled43.a3+r43*scaled43.a1;
t43=(canon43(aux43,2)-aux43)/2;
ct43=[1,r43,s43,t43];
sm43=ellchangecurve(scaled43,ct43);
to_small43(P)=ellchangepoint(ellchangepoint(ellchangepoint(P,cmin43),cs43),ct43);
from_small43(P)=ellchangepointinv(ellchangepointinv(ellchangepointinv(P,ct43),cs43),cmin43);
checkmodel43()={
  if(sm43.j!=E43.j,error("j invariant"));
  if(sm43.disc!=min43.disc*v43^12,error("discriminant"));
  for(i=1,5,if(denominator(nfalgtobasis(bn,sm43[i]))!=1,error("nonintegral model")));
  print("COEFF ",vector(5,i,Vec(nfalgtobasis(bn,sm43[i]))));
  my(pp=[p43[1],p43[2],ellsub(E43,ellmul(E43,p43[2],2),p43[1])]);
  for(i=1,3,my(pt=to_small43(pp[i]));if(!ellisoncurve(sm43,pt)||from_small43(pt)!=pp[i],error("control point"));
    print("KNOWN ",[i,Vec(nfalgtobasis(bn,pt[1])),Vec(nfalgtobasis(bn,pt[2]))]));
}
checkmodel43();
