s0=[2,3,5,509];
{
for(k=1,3,my(f=[p45,p15,m15][k],n=poldegree(f),r=polsturm(f));if(!polisirreducible(f),error("unexpected field polynomial"));my(o=List([(n+r)/2]));
 for(j=1,4,my(ff=factorpadic(f,s0[j],6));
   if(vecsum(Vec(apply(poldegree,ff[,1])))!=n || vecmax(Vec(ff[,2]))!=1,error("bad local decomposition"));
   listput(o,matsize(ff)[1]));
 print("COUNTS ",Vec(o)));
}
b=bnfinit(oth,1);if(bnfcertify(b,1)!=1 || b.cyc!=[2],error("missing outer class generation"));
ss=concat(vector(4,i,idealprimedec(b,s0[i])));cv=List();
{
for(i=1,#ss,my(v=bnfisprincipal(b,ss[i],1),z=v[1][1]);
 if(idealmul(b,idealhnf(b,v[2]),idealpow(b,b.gen[1],z))!=idealhnf(b,ss[i]),error("incorrect S-prime relation"));
 listput(cv,z%2));
print("OUTER S ",[1,Vec(cv)]);
}
