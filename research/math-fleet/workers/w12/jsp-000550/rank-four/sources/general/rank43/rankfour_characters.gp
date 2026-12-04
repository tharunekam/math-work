\\ Input: norm43_field, norm43_elliptic, saturate, and the complete Selmer scripts through cosets43.
\\ All four points are on the original model. Coordinates below are integral-basis coordinates for R and power-basis coordinates for S.
r3x43=[-56150496,-6520176,-48930480,-1119744,25520832,25345872];
r3y43=[-550912998240,-323286189120,840595110048,-277794839520,-172714073472,452515634208];
r3p43=apply(z->nfbasistoalg(bn,z~),[r3x43,r3y43]);
r4x43=(217453896*x^5-1315275408*x^4+4209347088*x^3-9946244664*x^2+9222032736*x-968125608)/107;
r4y43=(-7554616630704*x^5-62894021457024*x^4+391800498176160*x^3-669509153554896*x^2+96801918628608*x-103776459613344)/107;
r4p43=[Mod(r4x43,bn.pol),Mod(r4y43,bn.pol)];
allpts43=[p43[1],p43[2],r3p43,r4p43];
if(!prod(i=1,4,ellisoncurve(E43,allpts43[i])),error("invalid global point"));
lab43=matrix(0,4); siz43=0;
{
forprime(pp=11,1500,if(!setsearch(qs,pp),
 my(prs=idealprimedec(bn,pp));
 for(j=1,#prs,if(prs[j].f==1 && !idealval(bn,E43.disc,prs[j]) && vecmin(vector(4,i,idealval(bn,allpts43[i][1],prs[j])))>=0,
  my(md=nfmodprinit(bn,prs[j]),xs=vector(4,i,nfmodpr(bn,allpts43[i][1],md)),c2=nfmodpr(bn,E43.a2,md),c4=nfmodpr(bn,E43.a4,md),c6=nfmodpr(bn,E43.a6,md));
  for(rr=0,pp-1,if(rr^3+c2*rr^2+c4*rr+c6==0 && prod(i=1,4,xs[i]!=rr),
   my(vec43=vector(4,i,!issquare(xs[i]-rr)),aug=matconcat([lab43;Mat(vec43)]));
   if(matrank(Mod(aug,2))>siz43,lab43=aug;siz43++;print("CHARACTER ",[pp,j,rr,vec43]));if(siz43==4,break(3))))))));
}
if(siz43!=4,error("incomplete four-point independence"),print("FOUR INDEPENDENT GLOBAL POINTS"));
