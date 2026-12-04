default(parisizemax,500000000)
S=ellrankinit(ellinit([1,0,0,-250002984232,125626670675020864]));
B=S[3][1];print("field=",B.pol," disc=",B.disc," cyc=",B.cyc," cert=",bnfcertify(B));
print("rank from the same initialization=",ellrank(S)[1..2]);
quit;
