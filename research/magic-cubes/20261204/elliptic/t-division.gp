default(parisizemax,240000000);
run(t)={my(u=t^3,A=-(17*u^3+129*u^2+69*u+1)/(1-u)^3,B=3*(u^2+10*u+7)/(1-u)^2,f=A*x^3-3*x^2+B*x-1,h=(9-3*A*B)*x^2+(-3*B+9*A)*x+B^2-9,d=poldisc(f),E=ellinit([0,0,0,0,-432*d]),p=[4*(B^2-9),-4*(2*B^3-27*B+27*A)],change,M=ellminimalmodel(E,&change),P=ellchangepoint(p,change),w); if(!ellisoncurve(M,P),error("seed"));print(t," model ",M[1..5]," seed ",P);}
run(3/4);
run(7/9);
run(9/13);
run(12/13);
run(13/16);
run(12/19);
run(13/19);
run(16/19);
run(16/21);
run(19/21);
