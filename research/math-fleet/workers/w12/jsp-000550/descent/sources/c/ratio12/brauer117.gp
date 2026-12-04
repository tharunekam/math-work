ctAbsc(P)={my(X=P[1],Y=P[2],a=polcoef(recV,4),b=polcoef(recV,3),c=polcoef(recV,2),d=polcoef(recV,1),n=X^2-4*a,den=2*Y+d*X+2*b);if(den,return(n/den));if(n,error("infinite abscissa"));return((2*d*X+4*b)/(d^2-4*X-4*c));}
ctAb=vector(3,i,ctAbsc(ctP[i+1]));
for(i=1,#ctAb,if(#nfroots(pairnf,x^2-subst(Vpair,x,ctAb[i]))!=2,error("invalid Brauer divisor")));
print("ABSCISSA NORMS ",vector(#ctAb,i,[denominator(Vec(lift(ctAb[i]))),nfeltnorm(pairnf,ctAb[i])]));
print("DELTA REAL ",nfeltsign(pairnf,de117));
