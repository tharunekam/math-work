ki=2;E=ec6[ki];B=seeds6[ki][1];H=Hpts6[ki];
u=H[1];v=H[2];A=E.a2;D=E.a4;dpoly=x^4-2*(A+3*u)*x^2-8*v*x+(A+u)^2-4*(D+A*u+u^2);chi=dat6[3][2]/dat6[2][2];
lval(P)={if(#P==1||P[1]==H[1],error("singular line"));my(s=(P[2]+H[2])/(P[1]-H[1]),Q=ellsub(E,H,P));if((P[1]-Q[1])^2!=subst(dpoly,x,s),error("slope control"));return(s);}
ppairs=[[1,0],[-1,0],[0,2],[1,2],[-1,2],[2,0],[0,3],[-2,0]];
sl=vector(#ppairs,i,lval(elladd(E,ellmul(E,B,ppairs[i][1]),ellmul(E,H,ppairs[i][2]))));
triple6(i,j,k)={my(a=sl[i],b=sl[j],c=sl[k],N=(b-a)*c*x+(c-b)*a,V=(b-a)*x+(c-b),Z=sum(h=0,4,polcoef(dpoly,h)*N^h*V^(4-h)));return(Z/polcoef(Z,0));}
probes=[[1,2,3],[1,3,4],[2,3,5],[1,3,6],[2,3,7],[3,6,8]];
qt=vector(#probes,j,triple6(probes[j][1],probes[j][2],probes[j][3]));
ta=vector(#qt,j,vector(5,k,polcoef(qt[j],k-1)));
{for(j=1,#qt,my(cost=vecmax(vector(5,k,my(c=nfalgtobasis(pairnf,ta[j][k]));max(denominator(c),vecmax(apply(z->abs(z)*denominator(c),c))))));print("INTRINSIC ",[probes[j],logint(cost,10)]));}
{my(rows=0);forprime(p=11,400,if(setsearch(sNext,p)||poldisc(pairpoly)%p==0,next);my(rr=polrootsmod(pairpoly,p));for(j=1,#rr,my(r=rr[j]);iferr(my(C=red6(chi,r),co=vector(#qt,h,vector(5,k,red6(ta[h][k],r))),gs=vector(15,k,lift(red6(pairnf.zk[k],r))));if(!C||vecmin(vector(#co,h,co[h][5]!=0))==0,next);my(ok=vector(#co,h,vector(p+1,k,my(w=if(k==p+1,co[h][5],subst(Polrev(co[h]),x,Mod(k-1,p))));issquare(w/C))));print("FIBER ",[p,lift(r),gs,ok]);rows++,err,);if(rows>=52,break));if(rows>=52,break));}
