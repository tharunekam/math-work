\\ Exact point count for smooth W^3=t^6+1, including its three points at infinity.
count(p,n)={my(q=p^n,g=ffprimroot(ffgen(q)),mu=gcd(3,q-1),s=2*mu,t=g^0);for(i=1,q-1,my(c=t^6+1);s+=if(c==0,1,if(c^((q-1)/mu)==1,mu,0));t*=g);return(s)};
check(p)={my(a=ellap(ellinit([0,0,0,0,-432]),p),N=vector(4,j,count(p,j)),s=vector(4,j,1+p^j-N[j]),a1=-s[1],a2=-(s[2]+a1*s[1])/2,a3=-(s[3]+a1*s[2]+a2*s[1])/3,a4=-(s[4]+a1*s[3]+a2*s[2]+a3*s[1])/4,v=Pol([1,a1,a2,a3,a4,p*a3,p^2*a2,p^3*a1,p^4]));print("p=",p," E trace=",a," counts=",N," traces=",s," factor=",factor(v));if(v%(x^2-a*x+p)!=0 || v%((x^2-a*x+p)^2)==0,error("unexpected E factor multiplicity"));};
check(7)
