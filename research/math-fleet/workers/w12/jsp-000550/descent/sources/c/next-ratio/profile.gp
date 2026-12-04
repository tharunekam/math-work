default(realprecision,70);
profileAB(a,b)={
 my(d=9*a^2*x^6+16*a*b*x^5-50*a*b*x^3+16*a*b*x+9*b^2,g=content(d),f=d/g,c=pollead(f),h=c^5*subst(f,x,x/c),s=Vec(factor(abs(poldisc(h)))[,1]),red=polredbest(h,1),bn=bnfinit(red[1],1),cert=bnfcertify(bn),ps=concat(vector(#s,i,idealprimedec(bn,s[i]))),st=bnfsunit(bn,ps));
 print("PROFILE ",[a,b,g,c,red[1],bn.disc,bn.sign,bn.cyc,cert,s,#ps,st[5]]);
}
for(i=1,5,my(ab=[[2,3],[1,3],[1,4],[1,6],[1,12]][i]);profileAB(ab[1],ab[2]));
