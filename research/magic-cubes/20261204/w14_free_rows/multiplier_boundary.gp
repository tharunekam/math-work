default(parisizemax,600000000);
w='w;
D=1-x^3;Z=3*x*(x^6-x^3+1);H=x^9+3*x^6-6*x^3+1;K=x^9-6*x^6+3*x^3+1;
F=Z^3*w^3-3*Z*K^2*w^2+3*D*Z^2*K*w+H^3*(8*w^3-6*w^2)-D*K^3;
print("monic ",pollead(F,x)," degree ",poldegree(F,x));
A=factor(poldisc(F,x));print("discriminant degree & exponent ",vector(matsize(A)[1],i,[poldegree(A[i,1],w),A[i,2]]));
{for(i=1,matsize(A)[1],my(f=A[i,1]);if(f==w-1,next);print("degree ",poldegree(f,w)," zeros in [1,25/24] ",polsturm(f,[1,25/24])));}
{for(k=2,5,my(f=subst(F,w,k^2/(k^2-1)));print("k ",k," real roots ",polsturm(f)," rational roots ",nfroots(,f)));}
quit;
