red=x^6+10*x^4-10*x^3+4*x+10;
N=bnfinit(red,1);if(bnfcertify(N)!=1,error("base class/unit certificate failed"));
if(N.cyc!=[] || N.sign!=[0,3] || N.disc!=-407200000,error("unexpected field"));
S=[2,3,5,509];rels=[-1,2,3,5,509];prS=concat(vector(4,i,idealprimedec(N,S[i])));
if(#prS!=10,error("unexpected S places"));
writepol(z)={my(v=vector(6,j,polcoef(lift(z),j-1)),d=denominator(v));return([d,d*v]);}
u=varhigher("T",x);raw=9*u^6+32*u^5-100*u^3+32*u+36;
mon=9^5*subst(raw,u,u/9);
rr=nfroots(N,mon);if(#rr!=1,error("root-field embedding"));
thetaRoot=rr[1];if(minpoly(thetaRoot,u)!=mon,error("bad primitive root"));
print("DISCRIMINANTS ",[poldisc(raw,u),poldisc(mon,u),N.disc]);
print("THETA ",writepol(thetaRoot));
print("SCHARS ",vector(#prS,i,[prS[i].p,prS[i].e,prS[i].f]));
g=apply(v->nfbasistoalg(N,nffactorback(N,v)),bnfunits(N,prS)[1]);
if(#g!=13,error("wrong global dimension"));
gg=concat(g,rels);
{
for(i=1,#g,print("BASIS ",writepol(g[i]));
  my(fac=idealfactor(N,g[i]));
  for(j=1,matsize(fac)[1],if(!setsearch(S,fac[j,1].p),error("not an S unit"))));
for(i=1,#gg,my(a=gg[i]);print("NORM ",nfeltnorm(N,a)));
for(k=1,#prS,print("VAL ",vector(#gg,i,idealval(N,gg[i],prS[k])%2)));
}
forprime(p=7,71,if(!setsearch(S,p),print("GALOIS ",[p,Vec(apply(poldegree,factormod(mon,p)[,1]))])));
