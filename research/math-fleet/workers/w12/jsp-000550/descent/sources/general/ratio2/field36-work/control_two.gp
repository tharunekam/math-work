\\ Each witness is a degree-one good prime, pair root, cubic root and mask.
dct=lcm(vector(2,i,lcm(vector(#ellcontrols2[i],k,denominator(Vec(lift(ellcontrols2[i][k][1])))))));
ctchars=vector(2,i,List());span2=vector(2,i,[0]);pivs2=vector(2,i,List());
{
 forprime(pp=7,401,if((dct*poldisc(pairpoly))%pp,
  my(rr=polrootsmod(pairpoly,pp));
  for(j=1,#rr,my(rt=rr[j]);
   for(i=1,2,
    my(ee=qtwo[i][5],xx=ellcontrols2[i],u=vector(3,k,subst(lift([ee.a2,ee.a4,ee.a6][k]),y,rt)));
    my(cub=x^3+u[1]*x^2+u[2]*x+u[3],rs=polrootsmod(cub,pp));
    if(!poldisc(cub),next);
    for(h=1,#rs,
     my(v=vector(#xx,k,subst(lift(xx[k][1]),y,rt)-rs[h]));
     if(vecprod(v),
      my(mask=sum(k=1,#v,(!issquare(v[k]))*2^(k-1)));
      listput(ctchars[i],mask);
      if(!setsearch(span2[i],mask),
       listput(pivs2[i],[pp,lift(rt),lift(rs[h]),mask]);
       span2[i]=setunion(span2[i],Set(vector(#span2[i],k,bitxor(span2[i][k],mask)))))))))));
}
for(i=1,2,print("CHARS ",[i,Vec(Set(ctchars[i]))]," WITNESSES ",Vec(pivs2[i])));
