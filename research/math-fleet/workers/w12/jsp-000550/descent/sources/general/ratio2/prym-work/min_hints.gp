map_on_min=P->ellchangepoint(P,Umin);
for(i=1,#ellcontrols2[2],my(P=map_on_min(ellcontrols2[2][i]));if(!ellisoncurve(Emin,P),error("point mapping"));print("HINT ",enc(P[1])));
