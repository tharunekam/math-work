\\ Exact rank and arithmetic inputs for the signed j=1024 fiber.
E=ellinit([0,0,0,-36,-463810499712]); P=[13782,-1467648];
if(!ellisoncurve(E,P),error("seed off curve"));
R=ellrank(E,0,[P]);print("rank ",R);if(R[1]!=1||R[2]!=1,error("rank"));
L=elllocalred(E,2);print("minimal/two ",L);if(L[3]!=[1,0,0,0]||L[4]!=4,error("component index"));
if(gcd(E.disc,5*11*13)!=1,error("bad finite prime"));
V=vector(3,i,ellcard(E,[5,11,13][i]));print("good reductions ",V);if(V!=[3,17,18],error("orders"));
Q=ellmul(E,P,2);print("2P valuations ",[valuation(Q[1],2),valuation(Q[2],2)]);if(valuation(Q[1],2)!=-12||valuation(Q[2],2)!=-18,error("formal depth"));
if(P[1]%13!=2||P[2]%13!=0||valuation(P[2],2)!=8||valuation(3*P[1]^2-36,2)!=3,error("residue input"));
print("j=1024 arithmetic checks passed");
