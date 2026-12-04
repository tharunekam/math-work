default(realprecision,100);default(parisizemax,1800000000);
n36=polredbest(raw36);nf36=nfinit(n36);ss36=concat(vector(#s0,i,idealprimedec(nf36,s0[i])));
print("START ",getwalltime());
default(debug,2);b36=bnfinit(nf36,1);default(debug,0);
print("DISCOVERY ONLY ",b36.cyc," ",getwalltime());
writebin("ratio2/field36-work/provisional-36.bnf",b36);
u36=bnfunits(b36,ss36);print("CANDIDATE UNIT COUNT ",#u36[1]);
writebin("ratio2/field36-work/provisional-36-units.bin",u36);
