default(parisizemax,160000000);
wbase(vv)={my(D=vv*(1-vv),E=ellinit([0,0,0,0,16*D^2]),v,M=ellminimalmodel(E,&v),r=ellrank(M,0),T=elltors(M));print(vv," min ",M[1..5]," rank ",r[1..3]," free ",apply(p->ellchangepointinv(p,v),r[4])," tors ",T[1]," ",apply(p->ellchangepointinv(p,v),T[3]));}
for(i=1,5,wbase([1/3,1/4,2/5,3/7,((183/14)^3-1)/((183/14)^3-729)][i]));
