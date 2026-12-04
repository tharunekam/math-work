\\ New polynomial coordinate T=21t gives integral anchor -34.
Qpair=7^2*subst(Qpair,x,x/7);Vpair=7^4*subst(Vpair,x,x/7);polyNext=7^6*subst(polyNext,x,x/7);
if(Qpair*Vpair!=polyNext,error("scaling"));datNext=quartNext(-34);ecNext=datNext[5];
genNext=vector(2);genNext[1]=torNext(datNext);genNext[2]=onNext(datNext,266/9,nfroots(pairnf,x^2-subst(Vpair,x,266/9)/datNext[2])[1]);
for(j=1,2,if(!ellisoncurve(ecNext,genNext[j])||offNext(datNext,genNext[j])!=[-34,266/9][j],error("scaled rational direction")));
