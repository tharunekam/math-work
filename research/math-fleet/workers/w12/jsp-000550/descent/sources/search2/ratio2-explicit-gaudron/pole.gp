\\ Homogeneous Kummer coordinate upper height using only exact Q[a], a^5=2.
initEven(3);
ha=Mod(y,y^5-2);pA=knownEven(ha,5*(ha^3-2));
pb(A)={
 my(U=A[1],V=A[2],d=polcoef(U,1),e=polcoef(U,0),a=polcoef(V,0),b=polcoef(V,1));
 if(poldegree(U)!=2||polcoef(U,2)!=1||!e,error("unexpected chart"));
 if(rmodEven(V^2-fEven,U)!=0,error("invalid algebraic Mumford divisor"));
 my(T=6-d/e,N=9-3*d/e+1/e,Z=(a^2-a*b*d+b^2*e)/e^3);
 my(F0=72+32*T-100*T*N+32*T*N^2+18*N^3,xx=[1,T,N,(F0-2*Z)/(T^2-4*N)]);
 my(m=matrix(4,5,i,j,polcoef(lift(xx[i]),j-1,y)));m*=denominator(m);m/=gcd(concat(Vec(apply(Vec,Vec(m))))); 
 my(h=vecmax(vector(4,i,sum(j=1,5,abs(m[i,j])*(6/5)^(j-1)))));
 return(logint(ceil(h),2)+1);
}
for(k=1,5,pA=dblEven(pA);print("ASYMPTOTIC POLE ",[k,pb(pA)]));
