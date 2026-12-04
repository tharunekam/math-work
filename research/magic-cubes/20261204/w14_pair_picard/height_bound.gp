f=x^4+22*x^2-135;d=4*f;a=[4*(x^2-4*x+7)*(x^2+27),8*(x^2+27)*(x^4-6*x^3+30*x^2-98*x+81)];
l=(a[2]-36*d)/(6*a[1]);u=(a[2]+36*d)/(6*a[1]);lm=subst(l,x,-x);um=subst(u,x,-x);
D=l^3-lm^3;g=numerator(D)/pollead(denominator(D));q=sqrtnint(1,3);
fac=factor(denominator(D));h=prod(i=1,matsize(fac)[1],fac[i,1]^(fac[i,2]/3));if(denominator(D*h^3)!=1,error("denom"));g=D*h^3;
print("gap factored ",factor(g)," leading ",pollead(g)," squarefree ",gcd(g,deriv(g))," discr support ",factor(poldisc(g))[ ,1]~);
W(v,b)=[12*D/(v-b),36*D*(v+b)/(v-b)];
E=ellinit([0,0,0,0,-432*D^2]);P=W(l,lm);Q=W(u,um);
mapdeg(T)=if(T==[0],0,my(y=T[2]/(36*D));max(poldegree(numerator(y)),poldegree(denominator(y))));
print("map degrees of P,Q,P+Q ",[mapdeg(P),mapdeg(Q),mapdeg(elladd(E,P,Q))]);

radpol(p)=p/gcd(p,deriv(p));
support(v)=radpol(numerator(v)*denominator(v));
ram(v)={my(ff=factor(numerator(v)),df=factor(denominator(v)),F=1);for(i=1,matsize(ff)[1],if(ff[i,2]%3,F*=ff[i,1]));for(i=1,matsize(df)[1],if(df[i,2]%3,F*=df[i,1]));return(F);};

lv=((x^2+11)*(f-2048)-36*d)/(6*(f+1024));uv=((x^2+11)*(f-2048)+36*d)/(6*(f+1024));
A=lm^3-lv^3;B=l^3-lv^3;
Br=lcm(ram(D),lcm(ram(A),ram(B)));bad=lcm(support(A/D),support(B/D));common=gcd(Br,bad);
N=poldegree(Br);sr=poldegree(common);su=poldegree(bad)-sr;
ramInf=0;badInf=0;foreach([A,B,D],v,if((poldegree(numerator(v))-poldegree(denominator(v)))%3,ramInf=1));foreach([A/D,B/D],v,if(poldegree(numerator(v))!=poldegree(denominator(v)),badInf=1));N+=ramInf;sr+=badInf*ramInf;su+=badInf*(1-ramInf);
H(v)=max(poldegree(numerator(v)),poldegree(denominator(v)));
ra=H(A/D);bound=9*(-1+N+su+sr/3)-ra;print("branch count / badram / badunram / comparison height / bound / norm cap ",[N,sr,su,ra,bound,floor(bound/12)]);
print("joint branch polynomial bad primes ",factor(poldisc(g*f))[,1]~," gcd ",gcd(g,f));
print("canonical parameter with five exceptional places, height and norm cap ",[bound+27,floor((bound+27)/12)]);
print("actual unit maps ",[H((l^3+lm^3)/D),H((u^3+um^3)/D)]);
print("at 5,1 gap ",subst(D,x,1)*Mod(1,5)," P, Q, sum ",lift(subst([P,Q,elladd(E,P,Q)],x,1)*Mod(1,5)));
print("good mod 5 group order ",ellcard(ellinit([0,0,0,0,-432*subst(D,x,1)^2],5)));
quit;
