\\ One bounded discovery or certification per process.
probeaux43(pol,name,flagcert)={
 my(rp=polredbest(pol),nf,bb,S,scl,rr);
 print("REDUCED ",name," ",rp," time ",getwalltime());
 nf=nfinit(rp);S=concat(vector(#s0,i,idealprimedec(nf,s0[i])));
 print("FIELD ",name," disc ",nf.disc," fac ",factor(abs(nf.disc))," sign ",nf.sign," S places ",#S," time ",getwalltime());
 bb=bnfinit(nf,1);
 print("BNF ",name," provisional class ",bb.cyc," time ",getwalltime());
 scl=bnfsunit(bb,S)[5];print("provisional S-class ",name," ",scl[2]," time ",getwalltime());
 if(flagcert,rr=bnfcertify(bb,1);print("class-only certificate ",name," ",rr," time ",getwalltime()));
 return(1)
}
