s=readstr("opposite.gp");for(i=1,7,eval(s[i]));
D=S[1][1]^3-S[2][1]^3;F=model(D);g=F[1]*F[2]*F[3]^2;
{for(e=1,2,my(a0=if(e==1,g*f,g),b0=if(e==1,1,f),bn=47+4*e);
forprime(p=7,530,if(p%3!=1,next);my(a,b,ab);iferr(a=a0*Mod(1,p);b=b0*Mod(1,p);ab=a*b,ex,next);
if(poldegree(ab)!=51||poldegree(gcd(ab,deriv(ab)))!=0,next);my(tr=ellap(ellinit([0,0,0,0,-432]),p),z3=Mod(znprimroot(p),p)^((p-1)/3),mu=vector(3));
for(k=1,2,my(h=ceil(k*bn/3)-1-if(k==2,poldegree(b),0),poly=a^(k*(p-1)/3)*b^(((2*k)%3)*(p-1)/3),M=matrix(h,h,i,j,polcoef(poly,p*i-j)));for(j=0,2,mu[j+1]+=valuation(charpoly(z3^(j*k)*M,'x),'x-Mod(tr,p))));
print("twist ",e," p ",p," zeta ",lift(z3)," tr ",tr," multiplicity ",mu);if(vecmax(mu)==0,break)););}
quit;
