\\ Enumerate rational affine x whose square condition gives a curve of genus at most one.
parity(f)={my(F=factor(f),h=content(f));h=core(numerator(h)*denominator(h));for(i=1,matsize(F)[1],if(F[i,2]%2,h*=F[i,1]));h}
search(m,N,K)={my(W=1,U=1);for(i=1,m,[W,U]=[(2*t+1)*W+2*(t+1)*U,2*t*W+(2*t+1)*U]);my(b=4*(t+1),c=W^2,total=0);for(d=1,K,for(a=0,N,for(z=-N,N,if(gcd(gcd(a,z),d)!=1 || (a==0&&z<=0),next);my(x=(a*t+z)/d,f=(1+x)*(1+b*x)*(1+c*x));total++;if(f==0,next);my(n=poldegree(f),g=gcd(f,deriv(f)));if(n-2*poldegree(g)>4,next);my(h=parity(f));if(poldegree(h)<=4,print(m,"|",a,"|",z,"|",d,"|",h)))));print("FINISHED ",m," inputs ",total)}
quad(m,N,K)={my(W=1,U=1);for(i=1,m,[W,U]=[(2*t+1)*W+2*(t+1)*U,2*t*W+(2*t+1)*U]);my(b=4*(t+1),c=W^2,total=0);for(d=1,K,for(a=1,N,for(w=-N,N,for(z=-N,N,if(gcd(gcd(gcd(a,w),z),d)!=1,next);my(x=(a*t^2+w*t+z)/d,f=(1+x)*(1+b*x)*(1+c*x));total++;my(n=poldegree(f),g=gcd(f,deriv(f)));if(n-2*poldegree(g)>4,next);my(h=parity(f));if(poldegree(h)<=4,print(m,"|",a,"|",w,"|",z,"|",d,"|",h))))));print("FINISHED ",m," inputs ",total)}
quad(2,24,8)
quad(3,24,8)
