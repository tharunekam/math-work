ttNext=[-1,0,1,-2,2,-1/2,1/2,4,-1/7,8/5,-8/9,12,15/11,-20/11,-22,-34/21,38/27,-34/43,52/17,-106/5,129/76];
for(i=1,#ttNext,my(t=ttNext[i],r=nfroots(pairnf,x^2-subst(Vpair,x,3*t)/de117));print("QUARTIC117 ",[t,#r]));
