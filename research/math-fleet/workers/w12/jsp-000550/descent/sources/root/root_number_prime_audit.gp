primeAudit=List();
{for(i=1,#localA,
 my(ff=idealfactor(pairnf,localA[i]),ii=idealhnf(pairnf,1));
 for(j=1,matsize(ff)[1],listput(primeAudit,ff[j,1][1]);ii=idealmul(pairnf,ii,idealpow(pairnf,ff[j,1],ff[j,2])));
 if(ii!=idealhnf(pairnf,localA[i]),error("Hilbert argument ideal factorization mismatch"));
);}
primeAudit=Set(Vec(primeAudit));
if(!vecprod(vector(#primeAudit,i,isprime(primeAudit[i]))),error("unproved rational prime in Hilbert support"));
print("ROOT PRIME SUPPORT CERTIFIED ",primeAudit);
