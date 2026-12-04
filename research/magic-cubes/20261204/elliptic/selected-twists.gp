default(parisizemax,160000000);
tf(K)={my(E=ellinit([0,0,0,0,-432*K^2]),v,M=ellminimalmodel(E,&v),r=ellrank(M,0));print(K," min ",M[1..5]," change ",v," N=",ellglobalred(M)[1]," rank ",r[1..3]," roots ",apply(p->ellchangepointinv(p,v),r[4]));}
for(i=1,7,tf([19,37,91,657,1729,21691,489489][i]));
