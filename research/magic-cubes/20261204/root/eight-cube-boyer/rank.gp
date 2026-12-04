default(realprecision,60);
{d=1147627;E=ellinit([0,0,0,0,-432*d^2]);M=ellminimalmodel(E,&c);print("MODEL ",M[1..5]," CHANGE ",c);print("RANK ",ellrank(M,2));print("TORS ",elltors(M));V=[[72,115],[165,178],[618,619],[47/10,1047/10]];for(i=1,#V,a=V[i][2];b=-V[i][1];P=[12*d/(a+b),36*d*(a-b)/(a+b)];print("KNOWN ",V[i]," ",ellchangepoint(P,c)));}
