read("even.gp");read("bad3log_cells.gp");initEven(1);pr=3;
padJ=2500; precJ=O(3^padJ);
sqrtnear(v,z,h)={my(w);if(!issquare(v,&w),return([]));if(valuation(w-z,3)<h,w=-w);if(valuation(w-z,3)<h,return([]));return([w])}
fromJ(t,z)={my(s=1/(t-cEven));return([s,z*s^3]);}
{
tref=3^8+precJ;vref=3^9+precJ;zref=sqrtnear(subst(dOrig,x,tref),6,3)[1];wref=sqrtnear(subst(Polrev(Vec(dOrig)),x,vref),3,3)[1];my(t=tref,v=vref,Z=zref,W=wref);
my(A=fromJ(t,Z),B=fromJ(1/v,W/v^3));ref=pairEven(A[1],A[2],B[1],B[2],0);
}
N=128*3^4;
qlog3(A)={my(B=sumEven(multEven(A,N),ref),rr=polrootspadic(B[1],3,170),jr=[fromJ(tref,zref),fromJ(1/vref,wref/vref^3)]);if(#rr!=2,error("bad roots"));if(valuation(rr[1]-jr[1][1],3)<1,rr=Vecrev(rr));my(V=vector(2,i,subst(B[2],x,rr[i])-jr[i][2]),ds=vecmin(apply(v->valuation(v,3),V)),D=vector(2,i,subst(deriv(fEven),x,jr[i][1])));if(ds<4||vecmin(apply(v->valuation(v,3),D))!=0,error("bad log disk ",[ds,D]));my(L=[0,0]);for(i=1,2,my(s=jr[i][1],w=jr[i][2],df=D[i],dd=subst(deriv(deriv(fEven)),x,s),dw=V[i],p1=2/df,p2=-4*w*dd/df^3);L+=[p1*dw+p2*dw^2/2,s*p1*dw+(w*p1^2+s*p2)*dw^2/2]);
 my(U=L[1]/N,W=L[2]/N,ev=3*ds-1-valuation(N,3));if(ev<4,error("low precision ",ev));if(min(padicprec(U,3),padicprec(W,3))<4,error("insufficient absolute precision"));return([lift(U+O(3^4)),lift(W+O(3^4))]);}
asJ(P)=vector(2,i,P[i]*(1+precJ));
{
my(g=[[-1,9],[1,3],[2,30]]);print("GENERATORS ",vector(4,i,my(t,z);if(i==4,t=3^-19+precJ;z=sqrtnear(subst(Polrev(Vec(dOrig)),x,1/t),-3,6)[1]*t^3,t=g[i][1]+3^19+precJ;z=sqrtnear(subst(dOrig,x,t),g[i][2],6)[1]);qlog3(knownEven(t,z))));
for(i=1,#disksJ,my(r=disksJ[i],m=243,got=0);
 for(j=0,2186,my(t=r[1]+m*(j+2*3^7)+precJ,w=sqrtnear(subst(dOrig,x,t),r[2],5));if(#w,print("TERNLOG ",[r,qlog3(knownEven(t,w[1]))]);got=1;break));
 if(!got,error("no lift ",r)));
}
