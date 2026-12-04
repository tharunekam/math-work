recV=simplify(x^4*subst(Vpair,x,1/x));
if(polcoef(recV,0)!=1,error("not a monic quartic"));
{
my(aa=polcoef(recV,4),bb=polcoef(recV,3),cc=polcoef(recV,2),dd=polcoef(recV,1));
eNorm=ellinit([0,cc,0,bb*dd-4*aa,aa*dd^2+bb^2-4*aa*cc],pairnf);
Bnorm=torNext([0,1,recV,1,eNorm]);if(!ellisoncurve(eNorm,Bnorm),error("bad opposite point"));
print("NORM MODEL ",[eNorm.disc!=0,poldegree(minpoly(eNorm.j)),offNext([0,1,recV,1,eNorm],Bnorm)]);
my(ds=[1,poldisc(Qpair),poldisc(Vpair),poldisc(Qpair)*poldisc(Vpair)]);
for(i=1,4,my(n=#nfroots(pairnf,x^2-de117/ds[i]));if(n,error("unexpected quadratic subfield"));print("QUADRATIC CLASS ",[i,n]));
}
