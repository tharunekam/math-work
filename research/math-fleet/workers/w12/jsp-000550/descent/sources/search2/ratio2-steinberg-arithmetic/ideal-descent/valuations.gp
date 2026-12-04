read("../field.gp");
orig=readvec("../principals.jsonl"); ad=readvec("relations.jsonl");
V=concat(vector(#orig,i,[orig[i][1],orig[i][2],orig[i][3]]),vector(#ad,i,[ad[i][3],ad[i][4],ad[i][5]]));
qs=readvec("shared_primes.json")[1]; pts=vector(#qs,i,idealprimedec(nf,qs[i])); sp=[2,3,5,509];
{for(i=1,#V,
 my(al=Col(V[i][1]),n=nfeltnorm(nf,al),f=V[i][3],vals=List());
 if(n!=V[i][2],error("norm"));
 for(j=1,4,n/=sp[j]^valuation(n,sp[j]));
 for(k=1,#f,
  my(p=f[k][1],h=f[k][2],pos=setsearch(qs,p)); if(!isprime(p)||valuation(n,p)!=h,error("factor"));n/=p^h;
  if(!pos,if(h!=1,error("unresolved multiplicity"));next);
  my(dec=pts[pos],tot=0);for(l=1,#dec,my(t=idealval(nf,al,dec[l]));if(t,listput(vals,[p,l,dec[l].f,t]);tot+=dec[l].f*t));
  if(tot!=h,error("valuation norm mismatch"));
 ); if(n!=1,error("unfactored norm")); print(Vec(vals))
);}
