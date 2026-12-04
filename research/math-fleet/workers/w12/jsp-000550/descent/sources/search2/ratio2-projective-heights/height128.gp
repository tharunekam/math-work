\\ Exact original Kummer heights of [128]G_i and [128](G_i+G_j), via the even-sextic Cantor chart s=1/(t-3).
initEven(3);
hg=[knownEven(-1,9),knownEven(1,3),knownEven(2,30),infEven()];
hbits(A)={
 my(U=A[1],V=A[2],d=polcoef(U,1),e=polcoef(U,0),a=polcoef(V,0),b=polcoef(V,1));
 if(poldegree(U)!=2||polcoef(U,2)!=1||!e,error("unexpected affine chart"));
 if(rmodEven(V^2-fEven,U)!=0,error("invalid exact Mumford divisor"));
 my(T=2*cEven-d/e,N=cEven^2-cEven*d/e+1/e,Z=(a^2-a*b*d+b^2*e)/e^3);
 my(F0=72+32*T-100*T*N+32*T*N^2+18*N^3,X=[1,T,N,(F0-2*Z)/(T^2-4*N)]);
 my(nums=denominator(X)*X);if(denominator(nums)!=1,error("denominator"));nums=nums/gcd(nums);
 my(n=vecmax(apply(abs,nums)));return(logint(n,2));
}
for(i=1,4,for(j=i,4,my(A=if(i==j,hg[i],rawEven(hg[i],hg[j])));for(k=1,7,A=dblEven(A));print("HEIGHT BIT ",[i,j,hbits(A)])));
