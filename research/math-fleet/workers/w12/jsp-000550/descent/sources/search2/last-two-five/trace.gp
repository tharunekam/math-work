rC=bb/aa;f=9*aa^2*x^6+16*aa*bb*x^5-50*aa*bb*x^3+16*aa*bb*x+9*bb^2;
ori=[1,0];mon(q)=q/pollead(q);
negq(d)=[d[1],-d[2]];
plusq(a,b)={
 my(k=gcdext(a[1],b[1]),h=gcdext(k[3],a[2]+b[2]),z=h[3],U=mon(a[1]*b[1]/z^2));
 if(poldegree(U)==0,return(ori));
 my(V=((h[1]*(k[1]*a[1]*b[2]+k[2]*b[1]*a[2])+h[2]*(a[2]*b[2]+g))/z)%U);
 while(poldegree(U)>2,U=mon((g-V^2)/U);V=(-V)%U);
 if(poldegree(U)==0,return(ori));if((V^2-g)%U,error("Cantor remainder"));return([U,V]);
}
timesq(a,n)={my(r=ori);while(n,if(n%2,r=plusq(r,a));n\=2;if(n,a=plusq(a,a)));return(r);}
{
forprime(p=7,499,
 my(fm=f*Mod(1,p));if(poldegree(gcd(fm,deriv(fm)))>0,next);
 my(n=subst(hyperellcharpoly(fm),x,1),roots=polrootsmod(f,p));if(n%5||!#roots,next);
 rt=roots[1];if(rt==rC,next);g=simplify(x^6*subst(f,x,rt+1/x));if(poldegree(g)!=5,error("odd-degree model"));
 my(origP=[x,Mod(3*aa,p)],Om=[x,Mod(-3*aa,p)],s=1/(rC-rt),Tpt=[x-s,5*(aa*rC^3-bb)*s^3]);
 my(T=plusq(timesq(plusq(Om,negq(origP)),3),negq(plusq(Tpt,negq(origP)))),w=timesq(T,n/5));
 if(w!=ori,if(timesq(w,5)!=ori,error("non-five torsion"));print("TRACE ",[p,n,lift(rt),lift(w)]);break)
);
}
