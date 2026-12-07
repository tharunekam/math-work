default(parisizemax,2000000000);default(parisize,128000000);
N=210768; K=27*N^2-4; D=299856261311;
testE(name,E)={my(M=ellminimalmodel(E));print(name," coeffs=",E[1..5]," minimal=",M[1..5]," torsion=",elltors(M));my(R=ellrank(M,0));print(name," rank=",R);if(#R[4],for(i=1,#R[4],if(!ellisoncurve(M,R[4][i]),error("rank point"))));};
print("pari=",version()," factors=",factor(K));
testE("E2",ellinit([0,9,0,-6*K,K^2]));
testE("diagonal",ellinit([0,0,0,0,-432*D^2]));
testE("isogenous",ellinit([0,0,0,0,11664*D^2]));
quit
