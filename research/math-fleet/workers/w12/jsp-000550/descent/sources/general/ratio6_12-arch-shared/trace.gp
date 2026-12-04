f=9*x^6+16*rC*x^5-50*rC*x^3+16*rC*x+9*rC^2;
if(f-25*(x^3-rC)^2!=-16*(x^5-rC)*(x-rC),error("pole trace"));
for(i=1,#ordPr,my(p=ordPr[i],g=f*Mod(1,p));if(poldegree(gcd(g,deriv(g)))>0,error("singular model"));print("ORDER ",[p,subst(hyperellcharpoly(g),x,1)]));
p=trPr;rt=polrootsmod(f,p)[1];g=simplify(x^6*subst(f,x,rt+1/x));if(poldegree(g)!=5,error("odd model"));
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
origP=[x,Mod(3,p)];Om=[x,Mod(-3,p)];s=1/(rC-rt);Pt=[x-s,5*(rC^3-rC)*s^3];
G3=plusq(Pt,negq(origP));G4=plusq(Om,negq(origP));Tc=plusq(timesq(G4,3),negq(G3));if(subst(hyperellcharpoly(f*Mod(1,p)),x,1)!=trOrder,error("unverified group order"));W=timesq(Tc,trOrder/5);
print("TRACE REDUCTION ",[lift(rt),lift(g),lift(W)]);if(W==ori||timesq(W,5)!=ori,error("trace has zero image modulo five"));
