f=x^4+22*x^2-135;d=4*f;a=[4*(x^2-4*x+7)*(x^2+27),8*(x^2+27)*(x^4-6*x^3+30*x^2-98*x+81)];
l=(a[2]-36*d)/(6*a[1]);u=(a[2]+36*d)/(6*a[1]);lm=subst(l,x,-x);um=subst(u,x,-x);
D=l^3-lm^3;g=numerator(D)/pollead(denominator(D));q=sqrtnint(1,3);
fac=factor(denominator(D));h=prod(i=1,matsize(fac)[1],fac[i,1]^(fac[i,2]/3));if(denominator(D*h^3)!=1,error("denom"));g=D*h^3;
print("gap factored ",factor(g)," leading ",pollead(g)," squarefree ",gcd(g,deriv(g))," discr support ",factor(poldisc(g))[ ,1]~);
W(v,b)=[12*D/(v-b),36*D*(v+b)/(v-b)];
E=ellinit([0,0,0,0,-432*D^2]);P=W(l,lm);Q=W(u,um);
mapdeg(T)=if(T==[0],0,my(y=T[2]/(36*D));max(poldegree(numerator(y)),poldegree(denominator(y))));
print("map degrees of P,Q,P+Q ",[mapdeg(P),mapdeg(Q),mapdeg(elladd(E,P,Q))]);
{forprime(p=7,250,if(p%3!=1||denominator(content(g))%p==0,next);
my(gp=g*Mod(1,p));if(poldegree(gp)!=17||poldegree(gcd(gp,deriv(gp)))>0,next);
my(chi=ellap(ellinit([0,0,0,0,-432]),p),res=vector(2));
for(k=1,2,my(n=ceil(k*17/3)-1,c=gp^(k*(p-1)/3),M=matrix(n,n,i,j,polcoef(c,p*i-j)),bds=vector(2));
for(v=0,1,my(ix=select(i->i%2==v,[1..n]));bds[v+1]=valuation(charpoly(vecextract(M,ix,ix),'z),'z-Mod(chi,p)));
res[k]=bds;);print("p ",p," trace ",chi," k1,k2 even/odd index multiplicities ",res);
);}
quit;
