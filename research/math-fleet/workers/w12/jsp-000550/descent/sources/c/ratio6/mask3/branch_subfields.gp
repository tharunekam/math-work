origFac=nffactor(pairnf,Hmon);ds6=[1,poldisc(origFac[1,1]),poldisc(origFac[2,1]),poldisc(origFac[1,1])*poldisc(origFac[2,1])];
for(i=1,4,print("BRANCH SUBFIELD ",[i,#nfroots(pairnf,x^2-dgoal/ds6[i])]));
print("TARGET LOCAL REAL ",nfeltsign(pairnf,dgoal));
