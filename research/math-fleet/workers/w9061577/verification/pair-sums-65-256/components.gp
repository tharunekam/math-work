w77Singular(Q,v,p) = {
 if(#Q==1,return(0)); my(T=ellchangepointinv(Q,v)); if(denominator(T[1])%p==0 || denominator(T[2])%p==0,return(0)); numerator(T[1])%p==0 && numerator(T[2])%p==0;
}
w77Component(n,j,effort=0) = {
 if(j==0,error("nonzero j required")); my(M=24*abs(j),A=24*n-2*j*(j^2-1),wanted=if(j%2,0,6*j),ok=0); forstep(z=1,M-1,2,if((A-z^3+z-wanted)%M==0,ok=1;break)); if(!ok,print(["local",n,j]);return());
 my(d=core(6*j),v,E0=ellinit([-d^2,d^3*A]),E=ellminimalmodel(E0,&v),R=ellrank(E,effort),G=R[4]); if(R[2]!=#G,print(["rank-open",n,j,R[1],R[2],#G]);return()); my(L=w77Torsion(E),w=List(),ex=1,pp=Set(factor(abs(d))[,1]~)); for(i=1,#pp,my(p=pp[i]);if(numerator(v[1])%p!=0 && denominator(v[1])%p!=0,my(c=elllocalred(E,p)[4]);listput(w,[p,c]);ex=lcm(ex,c))); if(#w==0,print(["no-component-prime",n,j]);return()); if(ex>1 && #G>0,my(f=factor(ex));G=ellsaturation(E,G,f[matsize(f)[1],1]+1)); if(ex^#G*#L>1000000,print(["size-limit",n,j,ex,#G,#L]);return());
 my(matches=0);for(k=0,ex^#G-1,my(t=k,Q=[0]);for(i=1,#G,Q=elladd(E,Q,ellmul(E,G[i],t%ex));t=t\ex);for(i=1,#L,my(P=elladd(E,Q,L[i]),good=1);for(h=1,#w,if(!w77Singular(P,v,w[h][1]),good=0;break));matches+=good)); print(["component",n,j,E[1..5],R[2],#L,Vec(w),ex,ex^#G*#L,matches]);
}
