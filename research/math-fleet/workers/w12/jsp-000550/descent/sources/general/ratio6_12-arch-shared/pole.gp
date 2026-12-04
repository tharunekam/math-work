ha=Mod(y,y^5-rC);pA=knownEven(ha,5*(ha^3-rC));
polebits(A)={my(X=kappaData(A));if(!#X,error("missing pole Kummer coordinate"));my(m=matrix(4,5,i,j,polcoef(lift(X[i]),j-1,y)));m*=denominator(m);m/=gcd(concat(Vec(apply(Vec,Vec(m)))));my(b=vecmax(vector(4,i,sum(j=1,5,abs(m[i,j])*alphaUpper^(j-1)))));return(logint(ceil(b),2)+1);}
for(k=1,5,pA=dblEven(pA);print("ASYMPTOTIC POLE ",[k,polebits(pA)]));
