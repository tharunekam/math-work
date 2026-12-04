read("even.gp");read("bad2_cells.gp");initEven(0);pr=2;padJ=2500;pc=O(2^padJ);
FJ=fEven;
sqrtnear(v,z,h)={my(w);if(!issquare(v,&w),return([]));if(valuation(w-z,2)<h,w=-w);if(valuation(w-z,2)<h,return([]));return([w])}
r1=1+2^10+pc;r2=2^9+pc;w1=sqrtnear(subst(FJ,x,r1),3,5)[1];w2=sqrtnear(subst(FJ,x,r2),3,5)[1];
ref=pairEven(r1,w1,r2,w2,0);
N=2^5*9;
integrJ(a,b,d)={my(n=25,hh=(subst(FJ,x,a+d*x)%x^n)/b^2-1,rat=1+O(x^n),g=0);for(j=0,n-1,g+=binomial(-1/2,j)*rat;rat=(rat*hh)%x^n);my(S=sum(j=0,n-1,polcoef(g,j)*d/(b*(j+1))),T=sum(j=0,n-1,polcoef(g,j)*d^2/(b*(j+2))));return([S,a*S+T])}
qlog(A)={my(B=sumEven(multEven(A,N),ref),rr=polrootspadic(B[1],2,120));if(#rr!=2,error("root count ",rr));if(valuation(rr[1]-r1,2)<2,rr=Vecrev(rr));my(qq=[r1,r2],ww=[w1,w2],df=vector(2,i,rr[i]-qq[i]),ds=vecmin(apply(d->valuation(d,2),df)));if(ds<2,error("not near ",ds));for(i=1,2,if(valuation(subst(B[2],x,rr[i])-ww[i],2)<3,error("wrong ordinate")));my(I=vector(2,i,integrJ(qq[i],ww[i],df[i])),U=(I[1][1]+I[2][1])/N,V=(I[1][2]+I[2][2])/N);if(min(padicprec(U,2),padicprec(V,2))<7,error("insufficient absolute log precision"));return([lift(U+O(2^7)),lift(V+O(2^7))]);}
asJ(P)=vector(2,i,P[i]*(1+pc));
{
my(g=[[-1,9],[1,3],[2,30]]);print("GENERATORS ",vector(4,i,qlog(asJ(if(i==4,infEven(),knownEven(g[i][1],g[i][2]))))));
for(i=1,#disks2J,my(r=disks2J[i],iv=r[1],t=r[2]+2^30+pc,m=256,w,sq=if(iv,subst(FJ,x,t),subst(dOrig,x,t)),kk=0);
 for(j=0,3,t=r[2]+m*j+2^30+pc;sq=if(iv,subst(FJ,x,t),subst(dOrig,x,t));w=sqrtnear(sq,r[3],8);if(#w,kk=1;break));
 if(!kk,error("no lift in disk ",r));
 my(P=if(iv,knownEven(1/t,w[1]/t^3),knownEven(t,w[1])));
 print("DYADIC ",[r,qlog(P)]));
}
