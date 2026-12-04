dOrig=9*aa^2*x^6+16*aa*bb*x^5-50*aa*bb*x^3+16*aa*bb*x+9*bb^2;initEven(3);
kappaData(A)={my(U=A[1],V=A[2],d=polcoef(U,1),e=polcoef(U,0),a=polcoef(V,0),b=polcoef(V,1));
 if(poldegree(U)!=2||polcoef(U,2)!=1||!e,return([]));
 if(rmodEven(V^2-fEven,U)!=0,error("invalid genus-two divisor"));
 my(T=6-d/e,N=9-3*d/e+1/e,Z=(a^2-a*b*d+b^2*e)/e^3);if(T^2==4*N,return([]));
 my(F0=18*bb^2+16*aa*bb*T-50*aa*bb*T*N+16*aa*bb*T*N^2+18*aa^2*N^3);return([1,T,N,(F0-2*Z)/(T^2-4*N)]);}
primitiveRat(A)={my(X=kappaData(A));if(!#X,return([]));my(z=denominator(X)*X);if(denominator(z)!=1,error("rational denominator"));return(z/gcd(z));}

knownEven(t,z)={my(s=1/(t-cEven));return(pairEven(s,z*s^3,0,-3*aa,0));}
infEven()=pairEven(0,-3*aa,0,-3*aa,1);
