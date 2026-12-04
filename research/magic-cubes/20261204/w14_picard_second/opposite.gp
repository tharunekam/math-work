z=t^2;f=(z-81)*(z+15);d=-12*f;c=2304*f^2;
p=[4*(t-9)*(t-3)*(z+15),8*(t-9)*(z+15)*(t^3-9*t^2+21*t-81)];
iso(P)=[P[1]+4*c/P[1]^2,P[2]*(1-8*c/P[1]^3)];
p=iso(p);q=subst(p,t,-t);v=iso([f,(z-33)*f]);row(T)=[(T[2]-36*d)/(6*T[1]),(T[2]+36*d)/(6*T[1])];
S=apply(row,[p,q,v]);print("rows ",S);
W(a,b,D)=[12*D/(a-b),36*D*(a+b)/(a-b)];
model(D)={my(n=numerator(D),d=denominator(D),a=1,b=1,h=1);foreach([[n,1],[d,-1]],v,my(F=factor(v[1]));for(i=1,matsize(F)[1],my(q=F[i,1]/pollead(F[i,1]),u=F[i,2]*v[2]);h*=q^(u\3);if(u%3==1,a*=q,if(u%3==2,b*=q))));[D/(h^3*a*b^2),a,b];};
{for(i=1,2,for(j=i+1,3,my(a=S[i],b=S[j],D=a[1]^3-b[1]^3,F=model(D),E=ellinit([0,0,0,0,-432*D^2]),P=W(a[1],b[1],D),Q=W(a[2],b[2],D),R=elladd(E,P,Q),ds=poldegree(F[2]*F[3]^2),n1=poldegree(F[2]),n2=poldegree(F[3]));
print("pair ",[i,j]," branch finite degrees ",[n1,n2]," cube scalar ",F[1]," degree ",ds);
print("map degrees ",apply(z->max(poldegree(numerator(z)),poldegree(denominator(z))),apply(T->T[2]/(36*D),[P,Q,R])));
forprime(p=7,151,if(p%3!=1,next);my(c0,a,b,ab);iferr(c0=F[1]*Mod(1,p);a=F[2]*Mod(1,p);b=F[3]*Mod(1,p);ab=a*b,e,next);
if(!c0||poldegree(ab)!=n1+n2||poldegree(gcd(ab,deriv(ab)))!=0,next);
my(tr=ellap(ellinit([0,0,0,0,-432]),p),mult=0);
for(k=1,2,my(h=ceil(k*ds/3)-1-if(k==2,n2,0),pol=c0^(k*(p-1)/3)*a^(k*(p-1)/3)*b^(((2*k)%3)*(p-1)/3),M=matrix(h,h,i,j,polcoef(pol,p*i-j)));mult+=valuation(charpoly(M,'x),'x-Mod(tr,p)));
print("pair ",[i,j]," p ",p," rank bound ",mult);if(mult==2,break));));}
quit;
