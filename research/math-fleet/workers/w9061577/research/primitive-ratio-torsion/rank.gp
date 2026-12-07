\\ PARI/GP 2.15.4. All rank and torsion claims are on this single fixed model.
M=ellinit([0,0,0,0,13173^2]); G1=[78,13191]; G2=[2581635/5041,6279741978/357911]; T=[0,13173];
if(!ellisoncurve(M,G1)||!ellisoncurve(M,G2)||!ellisoncurve(M,T),error("point not on curve"));
R=ellrank(M,0,[G1,G2]); print("rank ",R); if(R[1]!=2||R[2]!=2,error("rank bounds"));
D=elltors(M); print("torsion ",D); if(D[1]!=3||ellorder(M,T)!=3,error("torsion"));
if(gcd(M.disc,23*31*71)!=1,error("invalid reduction prime"));
print("saturation to 2 ",ellsaturation(M,[G1,G2],2));
print("rank, torsion, good primes and given points passed");
