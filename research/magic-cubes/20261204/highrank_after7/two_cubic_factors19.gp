\\ Teichmuller-level cube obstructions at the branch fields of all three pair gaps.
default(parisizemax,768000000);
default(parisize,64000000);
dbl(P)={my(a=P[1],b=P[2],s=a^3,t=b^3);[b*(2*s-t)/(s+t),a*(2*t-s)/(s+t)];};
P4=dbl(dbl([x,1]));P16=dbl(dbl(P4));LL=[1,P4[2],P16[2]];
{rad(g)=
  my(a=numerator(g),b=denominator(g),A=factor(a),B=factor(b),f=pollead(a)/pollead(b));
  for(i=1,matsize(A)[1],f*=(A[i,1]/pollead(A[i,1]))^(A[i,2]%3));
  for(i=1,matsize(B)[1],f*=(B[i,1]/pollead(B[i,1]))^((-B[i,2])%3));
  if(poldegree(gcd(f,deriv(f)))||poldegree(f)%3,error("generic branch model"));
  f;
}
axes=[[1,2],[1,3],[2,3]];
f=vector(3,i,rad(LL[axes[i][2]]^3-LL[axes[i][1]]^3));

p=19;pr=[x^3+2,x^3+6];
{for(i=1,2,
  my(g=LL[axes[i][2]]^3-LL[axes[i][1]]^3,ff=Mod(1,p)*f[i]);
  print("axis ",axes[i]," squarefree cover degree ",poldegree(ff)," gcd derivative degree ",poldegree(gcd(ff,deriv(ff))));
  for(j=1,2,
    my(q=Mod(1,p)*pr[j],n=numerator(g)*Mod(1,p),d=denominator(g)*Mod(1,p));
    print("  polynomial ",pr[j]," irreducible ",polisirreducible(q)," cover multiplicity ",valuation(ff,q)," original gap valuation ",valuation(n,q)-valuation(d,q));
  );
);}
loc=[-1,0,oo];sel=[1,2,1];
{my(s=0);for(i=1,2,for(j=i+1,3,
  s++;my(P=pr[sel[s]],v=if(loc[i]==oo,1,subst(P,x,loc[i]))/if(loc[j]==oo,1,subst(P,x,loc[j])),a=Mod(v,19));
  print("locations ",loc[i]," ",loc[j]," norm class representative ",v," residue ",lift(a)," sixth power ",lift(a^6));
));}
quit;
