r10=x^10-5*x^8-100*x^7-235*x^6-300*x^5+405*x^4+1270*x^3-70*x^2-750*x-270;
r2=x^2+2545;
r20=polcompositum(r2,r10); if(#r20!=1||poldegree(r20[1])!=20,error("wrong compositum"));
dd=nfdisc(r20[1]); if(dd!=2^30*5^22*509^10,error("unexpected sign twist discriminator"));
print("ABS DISC 2 10 20 ",[abs(nfdisc(r2)),abs(nfdisc(r10)),abs(dd)]," FACTOR20 ",factor(abs(dd)));
