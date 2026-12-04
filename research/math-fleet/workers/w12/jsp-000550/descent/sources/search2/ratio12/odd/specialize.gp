initEven(5);
ep=if(pr==11,16,8);od=if(pr==11,27,63);
cdsOdd=[[0,36],[-1,39],[1,33],[-2,12],[2,60],[-1/2,285/8]];
liftOdd(t,q)={my(v=t+pr^6+O(pr^350),w=sqrt(subst(dOrig,x,v)));if(valuation(w-q,pr)<1,w=-w);return([v,w]);}
toOdd(t,z)={my(s=1/(t-5));return([s,s^3*z]);}
asOdd(a)=vector(2,i,a[i]*(1+O(pr^350)));
{
my(B=liftOdd(0,36),C=liftOdd(2,60),u=toOdd(B[1],B[2]),v=toOdd(C[1],C[2]));
refOdd=pairEven(u[1],u[2],v[1],v[2],0);
}
refkeyOdd=pedEven(refOdd);
zeroOdd(A)={my(V=pedEven(A)-refkeyOdd);if(vecmin(apply(z->padicprec(z,pr),V))<1,error("uncertain specialized key"));return(vecmin(apply(z->valuation(z,pr),V))>=1);}
atOdd(A)=zeroOdd(sumEven(A,refOdd));
gsOdd=vector(6,i,multEven(asOdd(if(i<=5,knownEven(cdsOdd[i+1][1],cdsOdd[i+1][2]),infEven())),od));
{
for(i=1,6,for(j=0,4,if(atOdd(multEven(gsOdd[i],2^j)),print("ORDER ",[i,2^j]);break)));
}
baseOdd=gsOdd[if(pr==11,2,1)];
lookOdd=vector(ep,j,if(j==1,refOdd,sumEven(refOdd,negEven(multEven(baseOdd,j-1)))));
indexOdd(A)={my(ss=select(j->zeroOdd(sumEven(A,lookOdd[j])),vector(ep,j,j)));if(#ss!=1,error("bad cyclic coordinate ",ss));return(ss[1]-1);}
print("ROWS ",vector(6,i,indexOdd(gsOdd[i])));
{
for(i=1,#listOdd,
 my(row=listOdd[i],iv=row[1],h=row[2],t0=row[3],z0=row[4],got=0,m=pr^h,poly=if(iv,Polrev(Vec(dOrig)),dOrig));
 for(j=0,pr^2,my(v=t0+m*(j+2*pr^3)+O(pr^350),s0=0,w);
   if(!issquare(subst(poly,x,v),&w),next);if(valuation(w-z0,pr)<h,w=-w);if(valuation(w-z0,pr)<h,next);
   my(P=if(iv,knownEven(1/v,w/v^3),knownEven(v,w)),J=multEven(P,od));
   print("CELL ",[row,indexOdd(J)]);got=1;break);
 if(!got,error("no lift ",row)));
}
