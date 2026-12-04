f=9*x^6+32*x^5-100*x^3+32*x+36;
if(f-25*(x^3-2)^2!=-16*(x^5-2)*(x-2),error("pole trace"));
for(i=1,3,my(p=[7,17,127][i],g=f*Mod(1,p));if(poldegree(gcd(g,deriv(g)))>0,error("singular model"));print("ORDER ",[p,subst(hyperellcharpoly(g),x,1)]));
p=127;rt=polrootsmod(f,p)[1];g=simplify(x^6*subst(f,x,rt+1/x));if(poldegree(g)!=5,error("odd model"));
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
origP=[x,Mod(3,p)];Om=[x,Mod(-3,p)];s=1/(2-rt);Pt=[x-s,30*s^3];
G3=plusq(Pt,negq(origP));G4=plusq(Om,negq(origP));Tc=plusq(timesq(G4,3),negq(G3));W=timesq(Tc,14640/5);
print("TRACE REDUCTION ",[lift(rt),lift(g),lift(W)]);if(W==ori||timesq(W,5)!=ori,error("trace has zero image modulo five"));
abe=Mat([[1,1,0,-1]~,[0,0,1,0]~,[0,1,1,-1]~,[1,2,1,-1]~]);if(matdet(abe)!=-1,error("Mordell-Weil index"));print("TRACE COORDINATES ",Vec(3*abe[,4]-abe[,3]));
