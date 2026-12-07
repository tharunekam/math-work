\\ Run with gp -f -q universal-rank.gp on PARI/GP 2.15.4.
N=210768; E=ellinit([0,-1,0,0,N^2]); P=[0,N];
rankdata=ellrank(E,0,[P]); print("rank ",rankdata); if(rankdata[1]!=1||rankdata[2]!=1,error("rank"));
T=elltors(E); print("torsion ",T); if(T[1]!=1,error("torsion"));
R=elllocalred(E,2); print("reduction at two ",R); if(R[3]!=[1,0,0,0]||R[4]!=4,error("local model"));
print("torsion-free seed saturation to 2 ",ellsaturation(E,[P],2));
for(j=1,8,Q=ellmul(E,P,j);print(j," ",[valuation(Q[1],2),valuation(Q[2],2)]));
if(ellmul(E,P,2)!=[1,-N],error("2P")); Q=ellmul(E,P,4); if(valuation(Q[1],2)!=-10||valuation(Q[2],2)!=-15,error("4P"));
if(E.disc%29==0||sum(a=0,28,(a^4-8*N^2*a+4*N^2)%29==0),error("halving"));
print("rank, component, index-two and residue checks passed");
