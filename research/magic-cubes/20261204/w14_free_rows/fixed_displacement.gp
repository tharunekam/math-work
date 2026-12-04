w='w;a=1/3;W=1+a^3;H0=a*(a^3-2);K0=1-2*a^3;D0=1-a^3;
z=(D0*K0^3-3*D0*W^2*K0*w+3*W*K0^2*w^2-W^3*w^3)/H0^3;
D=1-x^3;Z=3*x*(x^6-x^3+1);H=x^9+3*x^6-6*x^3+1;K=x^9-6*x^6+3*x^3+1;
F=Z^3*w^3-3*Z*K^2*w^2+3*D*Z^2*K*w+H^3*z-D*K^3;
if(subst(z,w,1)!=2||pollead(F,x)!=1,error("normalization"));
A=factor(poldisc(F,x));print("z(w) ",z,"; monic degree ",poldegree(F,x));
{for(i=1,matsize(A)[1],my(f=A[i,1],v=polsturm(f,[1,2]));print("discriminant factor degree ",poldegree(f,w)," exponent ",A[i,2]," roots in [1,2] ",v);if(f!=w-1&&v,error("unexpected root")));}
if(polsturm(subst(F,w,2))!=0,error("real branch"));
print("F(b,2) real roots: 0");
quit;
