w='w; om=Mod(y,y^2+y+1);
F(D,Z,H,K,U,z)=Z^3*U^3-3*Z*K^2*U^2+3*D*Z^2*K*U+H^3*z-D*K^3;
rr(h)=vecsort(nfroots(,h));
D=1-x^3; Z=3*x*(x^6-x^3+1); H=x^9+3*x^6-6*x^3+1; K=x^9-6*x^6+3*x^3+1;
f=F(D,Z,H,K,w,8*w^3-6*w^2); print("trace-three target degree ",poldegree(f,x)," leading ",pollead(f,x)," discriminant rational roots ",rr(poldisc(f,x)));
Z=1+x^3;H=x^4-2*x;K=1-2*x^3;
common(h)={my(a=polcoef(liftall(h),0,y),b=polcoef(liftall(h),1,y));gcd(a,b)};
{for(j=0,1,my(f=F(D,Z,H,K,om^j*w,27*w^3-9*w^2));print("trace-two target phase ",j," degree ",poldegree(f,x)," leading rational zeros ",rr(common(pollead(f,x)))," discriminant rational roots ",rr(common(poldisc(f,x)))));}
quit;
