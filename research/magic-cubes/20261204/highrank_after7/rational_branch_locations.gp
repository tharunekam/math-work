default(parisizemax,768000000);
dbl(P)={my(a=P[1],b=P[2],s=a^3,t=b^3);[b*(2*s-t)/(s+t),a*(2*t-s)/(s+t)];};
P4=dbl(dbl([x,1]));P16=dbl(dbl(P4));LL=[1,P4[2],P16[2]];
rr(P)={my(f=factor(P),S=Set([]));for(i=1,matsize(f)[1],if(poldegree(f[i,1])==1,S=setunion(S,[-polcoef(f[i,1],0)/pollead(f[i,1])])));S;};
den=setunion(rr(denominator(LL[2])),rr(denominator(LL[3])));
print("rational finite poles any L ",den);
print("rational finite zeros each L ",vector(3,i,rr(numerator(LL[i]))));
axes=[[2,3],[1,3],[1,2]];
{for(i=1,3,my(j=axes[i][1],k=axes[i][2],D=LL[k]^3-LL[j]^3,R=rr(numerator(D)));
  print("old root index ",[1,4,16][i]," other-gap rational zeros ",R," union possible finite branch ",setunion(R,den)," plus infinity");
);}
quit;
