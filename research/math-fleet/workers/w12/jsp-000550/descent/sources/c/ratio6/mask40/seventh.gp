read("../../../general/ratio2/twist4-certificate/even.gp");dOrig=9*x^6+96*x^5-300*x^3+96*x+324;initEven(5);pr=7;el=2;read("cells7.gp");

cdsOdd=[[0,18],[-1,21],[1,15],[-2,6],[2,42],[-1/2,141/8]];
liftOdd(t,q)={my(v=t+pr^6+O(pr^350),w=sqrt(subst(dOrig,x,v)));if(valuation(w-q,pr)<1,w=-w);return([v,w]);}
toOdd(t,z)={my(s=1/(t-5));return([s,s^3*z]);}
asOdd(a)=vector(2,i,a[i]*(1+O(pr^350)));
{
my(B=liftOdd(0,18),C=liftOdd(1,15),u=toOdd(B[1],B[2]),v=toOdd(C[1],C[2]));
refOdd=pairEven(u[1],u[2],v[1],v[2],0);
}
refkeyOdd=pedEven(refOdd);
zeroOdd(A)={my(V=pedEven(A)-refkeyOdd);if(vecmin(apply(z->padicprec(z,pr),V))<1,error("uncertain specialized key"));return(vecmin(apply(z->valuation(z,pr),V))>=1);}
atOdd(A)=zeroOdd(sumEven(A,refOdd));
sizeOdd=192;
npart=el^valuation(sizeOdd,el);coOdd=sizeOdd/npart;
gsOdd=vector(6,i,multEven(asOdd(if(i<=5,knownEven(cdsOdd[i+1][1],cdsOdd[i+1][2]),infEven())),coOdd));
tabOdd=[0];negTabOdd=[refOdd];
getIdx(Q)={my(ss=select(j->zeroOdd(sumEven(Q,negTabOdd[j])),vector(#negTabOdd,i,i)));
 if(#ss>1,error("nonunique image"));return(if(#ss,ss[1]-1,-1));}
appendGen(Q)={
 my(n=0,known=-1,sm=List());
 for(k=1,npart,my(R=multEven(Q,k));known=getIdx(R);
   if(known>=0,n=k;break);listput(sm,R));
 if(!n,error("not annihilated by group order"));
 my(old=#tabOdd,orig=tabOdd);for(k=1,n-1,for(i=1,old,
   my(R=if(i==1,sm[k],sumEven(orig[i],sm[k])));
   tabOdd=concat(tabOdd,[R]);negTabOdd=concat(negTabOdd,[sumEven(refOdd,negEven(R))])));
 return([n,known]);
}
relOdd=List();
for(i=1,6,listput(relOdd,appendGen(gsOdd[i])));
print("GROUP ",[pr,el,npart,#tabOdd,Vec(relOdd),vector(6,i,getIdx(gsOdd[i]))]);
{
for(i=1,#listOdd,
 my(row=listOdd[i],iv=row[1],h=row[2],t0=row[3],z0=row[4],got=0,m=pr^h,poly=if(iv,Polrev(Vec(dOrig)),dOrig));
 for(j=0,pr^2,my(v=t0+m*(j+2*pr^3)+O(pr^350),s0=0,w);
   if(!issquare(subst(poly,x,v),&w),next);if(valuation(w-z0,pr)<h,w=-w);if(valuation(w-z0,pr)<h,next);
   my(P=if(iv,knownEven(1/v,w/v^3),knownEven(v,w)),J=multEven(P,coOdd));
   print("CELL ",[row,getIdx(J)]);got=1;break);
 if(!got,error("no lift ",row)));
}
