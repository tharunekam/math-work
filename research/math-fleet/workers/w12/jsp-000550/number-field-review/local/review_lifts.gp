\\ An explicit six-coordinate square root will be checked over Q by Python.
fieldvector(z) = { my(p=lift(z),d=lcm(vector(6,i,denominator(polcoef(p,i-1))))); return([d,vector(6,i,d*polcoef(p,i-1))]); }
print("BASIS ",vector(#ug,i,fieldvector(ug[i])));
print("FORMS ",[fieldvector(aq),fieldvector(bq)]);
{
my(points43=[[1,0,0],[-2,1,65650],[-1,1,230413],[0,1,0],[1,1,229394],[2,1,32780],[6,1,197633],[-1,2,229394],[1,2,131180],[4,3,99425],[-14,5,32780],[-4,7,131180],[18,17,197633],[-20,19,229394]]);
my(T43=varhigher("liftroot",x));
for(k=1,#points43,
  my(p=points43[k][1],q=points43[k][2],m=points43[k][3]);
  my(tw=prod(i=1,#ug,if(bittest(m,i-1),ug[i],1)));
  my(coeff=ab2(27*p,q)/tw,rl=nfroots(bn,T43^2-coeff));
  if(#rl!=2 || rl[1]^2!=coeff,error("no square root ",points43[k]));
  print("LIFT ",[p,q,m,fieldvector(rl[1])]));
}
