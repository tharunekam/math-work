R3sm=[nfbasistoalg(bn,[6,-3,0,1,-6,-8]~),nfbasistoalg(bn,[-78,10,3,-8,27,31]~)];
R3=from_small43(R3sm); if(!ellisoncurve(sm43,R3sm)||!ellisoncurve(E43,R3)||to_small43(R3)!=R3sm,error("reference point invalid"));
print("R3 orig ",vector(2,i,Vec(nfalgtobasis(bn,R3[i])))); print("R3 min ",vector(2,i,Vec(nfalgtobasis(bn,ellchangepoint(R3,cmin43)[i]))));
