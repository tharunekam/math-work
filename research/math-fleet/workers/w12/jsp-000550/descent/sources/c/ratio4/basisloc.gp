dOrig=9*x^6+64*x^5-200*x^3+64*x+144;
pcD=700;ppD=Mod(y,y^3-2);initEven(5);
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
gD=concat(vector(4,i,knownEven([-1,1,-2,2][i],[15,9,12,36][i])),[infEven()]);
rD=pairEven(-1/5,12*(-1/5)^3,0,3,0);
LgenD(i)={my(t=[-30/9,-29/9][i]+O(2^pcD));return(knownEven(t,sqrt(subst(dOrig,x,t))));}
tableD(n,k,div)={my(gs=vector(2,i,vector(2^k-1,j,multEven(LgenD(i),div*j))),hits=Map());for(a=0,2^k-1,for(b=0,2^k-1,my(T=embedD(rD));if(a,T=sumEven(T,gs[1][a]));if(b,T=sumEven(T,gs[2][b]));my(key=keyD(T,n));if(!#key,error("bad formal point"));mapput(hits,key,1)));print("TABLE ",[n,k,div,#hits]);return(hits);}
maskD(v)=bitxor(bitxor(12*(v[1]%2),110*(v[2]%2)),bitxor(104*(v[3]%2),99*(v[4]%2)));
mkQ4(v)={my(T=[1,0]);for(i=1,5,my(n=if(v[i]==3,-1,v[i]));if(n,T=rawEven(T,if(n==1,gD[i],if(n==2,rawMult(gD[i],2),negEven(gD[i]))))));return(T);}

Nls=16;tab8=tableD(Nls,4,72);off8=vector(64);
{my(gs=vector(2,i,vector(7,j,multEven(LgenD(i),9*j))));for(k=0,63,my(a=k%8,b=k\8,T=embedD(rD));if(a,T=sumEven(T,negEven(gs[1][a])));if(b,T=sumEven(T,negEven(gs[2][b])));off8[k+1]=T);}
coord8(P)={my(out=List());for(k=0,63,my(key=keyD(sumEven(P,off8[1+k]),Nls));if(mapisdefined(tab8,key),listput(out,[k%8,k\8])));if(#out!=1,error("local coordinates not uniquely separated: ",Vec(out)));return(out[1]);}
for(i=1,5,print("GEN8 ",[i,coord8(embedD(rawMult(gD[i],9)))]));
