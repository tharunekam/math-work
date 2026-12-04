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
ptmasks43=vector(4,i,globmask43(up43(allpts43[i][1])-roote));
ptbasis43=vector(4,i,lift(matinverseimage(Mod(ker43,2),Mod(ptmasks43[i],2))));
if(matrank(Mod(Mat(ptmasks43),2))!=4,error("dependent global classes"));
if(matsize(ker43)[2]!=4,error("different 2-Selmer upper bound"));
for(i=1,4,print("RANK FOUR POINT ",i," original integral-basis coordinates ",vector(2,j,Vec(nfalgtobasis(bn,allpts43[i][j])))," Kummer mask ",println43(ptmasks43[i],2)," Selmer basis ",Vec(ptbasis43[i])));
print("CERTIFIED EXACT RANK 4");
