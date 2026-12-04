p=7;N=650;h=O(7^N);F=9*x^6+96*x^5-300*x^3+96*x+324;
roots=polrootspadic(F,p,N);sel=select(z->valuation(z-4,p)>0,roots);if(#sel!=1,error("simple root absent"));B=sel[1];L=subst(deriv(F),x,B);
f0=simplify(L^4*(x/L)^6*subst(F,x,B+L/x));f=Polrev(vector(6,i,polcoef(f0,i-1)));if(valuation(polcoef(f0,6),p)<N-3||valuation(pollead(f)-1,p)<N-3,error("odd transform"));
unit()=[x^0,0*x];
mon(a)=a/pollead(a);
red(U,V)={while(poldegree(U)>2,U=mon((f-V^2)\U);V=(-V)%U);if(poldegree(U)==0,return(unit()));return([U,V%U]);}
double(A)={if(poldegree(A[1])==0,return(A));my(U=A[1],V=A[2],k=((f-V^2)\U)*lift(1/Mod(2*V,U))%U);return(red(U^2,V+U*k));}
add(A,C)={if(poldegree(A[1])==0,return(C));if(poldegree(C[1])==0,return(A));if(A==C,return(double(A)));if(A[1]==C[1] && A[2]==-C[2],return(unit()));
my(U=A[1]*C[1],V=A[2]+A[1]*(((C[2]-A[2])*lift(1/Mod(A[1],C[1])))%C[1]));return(red(U,V));}
neg(A)=[A[1],-A[2]];
mul(A,n)={if(n==0,return(unit()));my(a=A);forstep(i=logint(n,2)-1,0,-1,a=double(a);if(bittest(n,i),a=add(a,A)));return(a);}
fromP(t,z)={my(s=L/(t-B));return([x-s,z*s^3/L]);}
plusinf=[x,3*L^2];minusinf=neg(plusinf);
sqrt_at(t,z,j,inv)={my(v=if(inv,subst(Polrev(Vec(F)),x,t),subst(F,x,t)),u);if(!issquare(v,&u),return([]));if(valuation(u-z,p)<j,u=-u);if(valuation(u-z,p)<j,return([]));return([u]);}
near(t,z,k,iv)={for(j=0,350,my(a=t+p^k*(j+2*p^4)+h,w=sqrt_at(a,z,k,iv));if(#w,return(if(iv,fromP(1/a,w[1]/a^3),fromP(a,w[1])))));error("no local point ",[t,z,k,iv]);}
ref=add(near(0,-18,6,0),near(1,-15,6,0));
key(A)=[polcoef(A[1],1),polcoef(A[1],0),polcoef(A[2],1),polcoef(A[2],0)];
zeroeq(A)={my(v=key(A)-key(ref));if(vecmin(apply(x->padicprec(x,7),v))<1,error("precision error"));return(vecmin(apply(x->valuation(x,7),v))>=1);}
Jmap(Q)=mul(add(Q,minusinf),3);
point=[[-1,21],[1,15],[-2,6],[2,42],[-1/2,141/8]];
g=vector(6,i,if(i<6,Jmap(near(point[i][1],point[i][2],6,0)),Jmap(near(0,-3,8,1))));
back=vector(64,j,my(a=(j-1)%16,b=(j-1)\16,A=mul(g[1],a),C=mul(g[2],b));add(ref,neg(add(A,C))));
coord(A)={my(ok=select(i->zeroeq(add(A,back[i])),[1..64]));if(#ok!=1,error("coordinate nonunique"));return(ok[1]-1);}
print("ORDERS ",[coord(mul(g[1],16)),coord(mul(g[2],4))]);print("GLOBAL ",vector(6,i,coord(g[i])));
for(i=1,#signed6,my(w=signed6[i]);print("LOCAL ",[w,coord(Jmap(near(w[3],w[4],w[2],w[1])))]));
