\\ Exact original Kummer heights of [128]G_i and [64](G_i+G_j), via the even-sextic Cantor chart s=1/(t-3).
dOrig=36*x^6+96*x^5-300*x^3+96*x+81;initEven(3);
base32(t,z)={my(s=1/(t-3));return(pairEven(s,z*s^3,0,-6,0));}
hg=[base32(-1,15),base32(1,3),base32(-2,39),base32(2,57),pairEven(0,-6,0,-6,1)];
hbits(A)={
 my(U=A[1],V=A[2],d=polcoef(U,1),e=polcoef(U,0),a=polcoef(V,0),b=polcoef(V,1));
 if(poldegree(U)!=2||polcoef(U,2)!=1||!e,error("unexpected affine chart"));
 if(rmodEven(V^2-fEven,U)!=0,error("invalid exact Mumford divisor"));
 my(T=2*cEven-d/e,N=cEven^2-cEven*d/e+1/e,Z=(a^2-a*b*d+b^2*e)/e^3);
 my(F0=162+96*T-300*T*N+96*T*N^2+72*N^3,X=[1,T,N,(F0-2*Z)/(T^2-4*N)]);
 my(nums=denominator(X)*X);if(denominator(nums)!=1,error("denominator"));nums=nums/gcd(nums);
 my(n=vecmax(apply(abs,nums)));return(logint(n,2));
}
for(i=1,5,for(j=i,5,my(A=if(i==j,hg[i],rawEven(hg[i],hg[j])));for(k=1,7,A=dblEven(A));print("HEIGHT BIT ",[i,j,hbits(A)])));
