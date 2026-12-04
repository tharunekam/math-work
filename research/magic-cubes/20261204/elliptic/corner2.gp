default(parisizemax,160000000);
E=ellinit([0,0,0,0,16*(-464642355303673022253367296/1787037838368723237632365927)^2]);M=ellminimalmodel(E,&c);r=ellrank(M,0);print("MODEL ",M[1..5]," CHANGE ",c," RANK ",r[1..3]," BASIS ",r[4]," TORS ",elltors(M));
