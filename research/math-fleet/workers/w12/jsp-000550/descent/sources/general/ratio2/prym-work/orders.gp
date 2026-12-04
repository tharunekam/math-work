F(x)=x*(x^2-1)*(x^2-4);
D(x)=9*x^6+32*x^5-100*x^3+32*x+36;
bad=polresultant(polresultant(F(y)-2*F(x),deriv(F(y),y),y),deriv(F(x)),x);print("BAD ",factor(abs(bad)));
orderpr(p)={my(ss=List(),cc=[1],samples=List());for(d=1,4,my(q=p^d,g=ffprimroot(ffgen(ffinit(p,d),'a)),M=Map(),bag=List(),v0=0*g,n2=q+2,n5=0);
for(k=0,q-1,my(a=if(k==0,v0,g^(k-1)),b=F(a),n=0);if(mapisdefined(M,b,&n),n++,n=1);mapput(M,b,n);listput(bag,2*b);my(v=D(a));n2+=if(v==0,0,if(issquare(v),1,-1)));
for(k=1,#bag,my(n=0);if(mapisdefined(M,bag[k],&n),n5+=n));my(h=gcd(5,q-1));if((2+v0)^((q-1)/h)==1,n5+=h);listput(samples,[n2,n5]);listput(ss,n2-n5);cc=concat(cc,-sum(i=1,d,cc[d-i+1]*ss[i])/d));
my(P=concat(cc,vector(4,i,cc[5-i]*p^i)),N=vecsum(P));print("ORDER ",[p,Vec(samples),P,N,factor(N)]);}
forprime(p=7,19,if(bad%p,orderpr(p)));
