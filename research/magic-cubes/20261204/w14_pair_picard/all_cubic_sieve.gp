f=x^4+22*x^2-135;d=4*f;a=[4*(x^2-4*x+7)*(x^2+27),8*(x^2+27)*(x^4-6*x^3+30*x^2-98*x+81)];
l=(a[2]-36*d)/(6*a[1]);u=(a[2]+36*d)/(6*a[1]);lm=subst(l,x,-x);um=subst(u,x,-x);
D=l^3-lm^3;g=numerator(D)/pollead(denominator(D));q=sqrtnint(1,3);
fac=factor(denominator(D));h=prod(i=1,matsize(fac)[1],fac[i,1]^(fac[i,2]/3));if(denominator(D*h^3)!=1,error("denom"));g=D*h^3;
print("gap factored ",factor(g)," leading ",pollead(g)," squarefree ",gcd(g,deriv(g))," discr support ",factor(poldisc(g))[ ,1]~);
W(v,b)=[12*D/(v-b),36*D*(v+b)/(v-b)];
E=ellinit([0,0,0,0,-432*D^2]);P=W(l,lm);Q=W(u,um);
mapdeg(T)=if(T==[0],0,my(y=T[2]/(36*D));max(poldegree(numerator(y)),poldegree(denominator(y))));
print("map degrees of P,Q,P+Q ",[mapdeg(P),mapdeg(Q),mapdeg(elladd(E,P,Q))]);
{for(e=1,2,my(h=g*f^e,bn=17+4*e,bb=if(e==2,f,1),aa=if(e==2,g,g*f));
 forprime(p=7,800,if(p%3!=1,next);my(a=aa*Mod(1,p),b=bb*Mod(1,p),z=a*b);if(poldegree(z)!=poldegree(aa*bb)||poldegree(gcd(z,deriv(z)))!=0,next);
 my(tr=ellap(ellinit([0,0,0,0,-432]),p),mu=vector(3),z3=Mod(znprimroot(p),p)^((p-1)/3));
 for(k=1,2,my(n=ceil(k*bn/3)-1-if(k==2,poldegree(b),0),v=a^(k*(p-1)/3)*b^(((2*k)%3)*(p-1)/3),M=matrix(n,n,i,j,polcoef(v,p*i-j)));for(j=0,2,mu[j+1]+=valuation(charpoly(z3^(j*k)*M,'z),'z-Mod(tr,p))));
 print("e ",e," p ",p," generator ",lift(z3)," trace ",tr," total multiplicity ",mu);if(vecmax(mu)==0,break)););}
quit;
