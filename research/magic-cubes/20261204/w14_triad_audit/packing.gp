read("inputs.gp");
Lo2=693147/10^6;Hi2=693148/10^6;
bitfl(a,b)={my(k=logint(a,2)-logint(b,2));if(a/b<2^k,k-1,k);};
{interval(E,P,d)=my(Q=ellmul(E,P,32),a=numerator(Q[1]),b=denominator(Q[1]),g=gcd(abs(a),d),e=if(d%3,9,1),M=max(abs(a)^3,d^2*b^3),lo=bitfl(M,32*g^2*e),hi=bitfl(5*M,g^2)+1);if(lo<=0,error("bound sign"));[lo*Lo2,hi*Hi2]/(3*1024);}
{for(j=1,#Cases,my(C=Cases[j],r=C[1],d=C[2],E=ellinit(if(d%2,[0,0,1,0,(d^2-1)/4],[0,0,0,0,d^2/4])),P=C[3],diag=apply(t->interval(E,t,d),P),Q=matrix(r,r),eps=0);
for(i=1,r,for(k=1,i,my(b=if(i==k,diag[i],my(h=interval(E,elladd(E,P[i],P[k]),d));[h[1]-diag[i][2]-diag[k][2],h[2]-diag[i][1]-diag[k][1]]/2));Q[i,k]=Q[k,i]=(b[1]+b[2])/2;eps=max(eps,(b[2]-b[1])/2)));
my(low=Q-r*eps*matid(r),upper=Q+r*eps*matid(r));for(i=1,r,if(matdet(low[1..i,1..i])<=0,error("Gram positivity")));
my(e=if(d%3,9,1),lb=2*logint(d^64,2)*Lo2/(9*64)-(logint((32*e)^64,2)+1)*Hi2/(3*64),k=r\2,PiLo=314/100);
my(vol=if(r%2,2^(k+1)*PiLo^k/prod(h=0,k,2*h+1),PiLo^k/k!),u=matdet(upper),cap=sqrtint(floor(u*(4/lb)^r/vol^2)));
if(cap>C[4],error("weaker than checked cap"));print("rank ",r," exact norm lower ",lb," Gram covariance sqrt < ",sqrtint(floor(u))+1," independent index cap ",cap," published cap ",C[4]););}
quit;
