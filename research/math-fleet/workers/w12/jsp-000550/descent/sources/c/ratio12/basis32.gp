dOrig=9*x^6+192*x^5-600*x^3+192*x+1296;
pcD=1300;ppD=Mod(y,y^3-2);initEven(5);
embedD(A)=[A[1]*(1+O(2^pcD)),A[2]*(1+O(2^pcD))];
homD(P,q,u,d,n)=sum(j=0,n,polcoef(P,j)*u^j*d^(n-j));
vdD(a)={my(z=lift(a));return(vecmin(vector(3,i,i-1+3*min(pcD,valuation(polcoef(z,i-1),2)))));}
pdD(a)={my(z=lift(a));return(vecmin(vector(3,i,i-1+3*min(pcD,padicprec(polcoef(z,i-1),2)))));}
redD(a,n)={my(z=lift(a));return(vector(3,i,lift(Mod(polcoef(z,i-1),2^ceil((n+1-i)/3)))));}
keyD(A,n)={
 my(d=ppD^2-(5-ppD^2)*x,U=homD(A[1],0,x,d,2),V=homD(A[2],0,x,d,3)/4,H=(x+1)^3+x^3);
 U=U/polcoef(U,2);V=rmodEven(V-H,U)/2;
 my(w=[polcoef(U,1),polcoef(U,0),polcoef(V,1),polcoef(V,0)]);
 if(vecmin(vector(4,i,pdD(w[i])))<n,error("short precision"));
 if(vecmin(vector(4,i,vdD(w[i])))<0,return([]));return(vector(4,i,redD(w[i],n)));
}
gD=concat(vector(5,i,knownEven([-1,1,-2,2,-1/2][i],[39,33,12,60,285/8][i])),[infEven()]);
rD=pairEven(-1/5,36*(-1/5)^3,0,3,0);
LgenD(i)={my(t=[-30/3,-29/3][i]+O(2^pcD));return(knownEven(t,sqrt(subst(dOrig,x,t))));}
tableD(n,k,div)={my(gs=vector(2,i,vector(2^k-1,j,multEven(LgenD(i),div*j))),hits=Map());for(a=0,2^k-1,for(b=0,2^k-1,my(T=embedD(rD));if(a,T=sumEven(T,gs[1][a]));if(b,T=sumEven(T,gs[2][b]));my(key=keyD(T,n));if(!#key,error("bad formal point"));mapput(hits,key,1)));print("TABLE ",[n,k,div,#hits]);return(hits);}

levD=vector(3);
{
my(top=32);
my(pows=vector(2,i,vector(top-1,j,multEven(LgenD(i),9*j))));
off32=vector(top^2);
for(k=0,top^2-1,my(a=k%top,b=k\top,T=embedD(rD));if(a,T=sumEven(T,negEven(pows[1][a])));if(b,T=sumEven(T,negEven(pows[2][b])));off32[1+k]=T);
for(h=3,5,levD[h-2]=tableD(7+3*h,4,9*2^h));
}
coord32(P)={
 my(a0=0,b0=0,step=1);
 for(h=3,5,my(m=2^h,n=7+3*h,V=List());forstep(a=a0,m-1,step,forstep(b=b0,m-1,step,my(k=keyD(sumEven(P,off32[1+a+32*b]),n));if(mapisdefined(levD[h-2],k),listput(V,[a,b]))));if(#V!=1,error("ambiguous local vector",h,Vec(V)));a0=V[1][1];b0=V[1][2];step=m);
 return([a0,b0]);
}
for(i=1,6,print("GEN32 ",[i,coord32(embedD(rawMult(gD[i],9)))]));
