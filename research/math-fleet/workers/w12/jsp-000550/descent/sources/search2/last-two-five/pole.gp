ha=Mod(y,y^5-aa^4*bb)/aa;pA=knownEven(ha,5*(aa*ha^3-bb));alphaUpper=4;if(alphaUpper^5<=aa^4*bb,error("pole conjugate bound"));
polebits(A)={my(X=kappaData(A));if(!#X,error("missing pole Kummer coordinate"));my(m=matrix(4,5,i,j,polcoef(lift(X[i]),j-1,y)));m*=denominator(m);m/=gcd(concat(Vec(apply(Vec,Vec(m)))));my(b=vecmax(vector(4,i,sum(j=1,5,abs(m[i,j])*alphaUpper^(j-1)))));return(logint(ceil(b),2)+1);}
for(k=1,5,pA=dblEven(pA);print("ASYMPTOTIC POLE ",[k,polebits(pA)]));
