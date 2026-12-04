dOrig=9*x^6+16*rC*x^5-50*rC*x^3+16*rC*x+9*rC^2;initEven(3);
kappaData(A)={my(U=A[1],V=A[2],d=polcoef(U,1),e=polcoef(U,0),a=polcoef(V,0),b=polcoef(V,1));
 if(poldegree(U)!=2||polcoef(U,2)!=1||!e,return([]));
 if(rmodEven(V^2-fEven,U)!=0,error("invalid genus-two divisor"));
 my(T=6-d/e,N=9-3*d/e+1/e,Z=(a^2-a*b*d+b^2*e)/e^3);if(T^2==4*N,return([]));
 my(F0=18*rC^2+16*rC*T-50*rC*T*N+16*rC*T*N^2+18*N^3);return([1,T,N,(F0-2*Z)/(T^2-4*N)]);}
primitiveRat(A)={my(X=kappaData(A));if(!#X,return([]));my(z=denominator(X)*X);if(denominator(z)!=1,error("rational denominator"));return(z/gcd(z));}
