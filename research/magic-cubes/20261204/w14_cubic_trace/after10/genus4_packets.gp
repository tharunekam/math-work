\\ Given Y^2=F(t), classify finite non-Weierstrass P with >=3 points in |3P|.
packets(F)={
  my(a='y,v='x,cfs=vector(7,n,subst(derivn(F,n-1,'t)/(n-1)!,'t,a)));
  my(s=cfs[1],c=cfs[2]/2,e=(s*cfs[3]-c^2)/2);
  my(A=v^2-s^3*cfs[7],B=-2*e*v-s^3*cfs[6],C=-2*c*s*v+e^2-s^3*cfs[5],D=-2*s^2*v+2*c*e*s-s^3*cfs[4]);
  my(u=B^2-3*A*C,w=B*C-9*A*D,h=C^2-3*B*D);
  my(R=gcd(gcd(polresultant(u,w,v),polresultant(u,h,v)),polresultant(w,h,v)),factors=factor(gcd(R,deriv(R,a))),ok=[]);
  for(i=1,matsize(factors)[1],
    my(K=factors[i,1]);if(s%K==0,next);
    my(z=Mod(a,K),G=gcd(gcd(subst(u,a,z),subst(w,a,z)),subst(h,a,z)));
    my(n=poldegree(G/gcd(G,deriv(G,v))));if(n>=2,ok=concat(ok,[[lift(K),n]])));
  ok
};
{
  p=157;known=[0,54000,-12288000];
  for(i=1,3,
    my(A=[0,-15,-120][i],B=[1,22,506][i]);
    for(j=i,3,
      my(W=256*(-3*A*y^2-9*B*y+A^2)^3+known[j]*(4*A^3+27*B^2)*(y^3+A*y+B)^2,fac=factor(W));
      for(h=1,matsize(fac)[1],
        my(K=fac[h,1],roots=polrootsmod(K,p),empty=[]);
        if(#roots!=poldegree(K),error("bad or nonsplit model parameter"));
        for(k=1,#roots,my(a=roots[k],F=(t^2+a)^3+A*(t^2+a)+B);
          if(!poldisc(F,t),error("bad genus-two model"));
          if(!#packets(F),empty=concat(empty,lift(a))));
        print("pair ",i,",",j," parameter factor ",K," packet-free reductions ",empty))));
  L=[t^6+1,(t^2+1)^3-125/128,(t^2+1)^3-128/125,(t^2+5/2)^3-15*(t^2+5/2)+22];
  for(i=1,#L,my(R=packets(L[i]));print("exact model ",i," ",L[i]," finite x and additional triple fibers ",R);
    for(j=1,#R,if(R[j][2]!=3,error("noncyclic trigonal candidate"))));
}
quit;
