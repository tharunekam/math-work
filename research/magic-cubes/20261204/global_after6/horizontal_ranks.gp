for(i=1,2,a=[35,5][i];b=[34,2][i];d=a^3-b^3;E=ellinit([0,0,0,0,-432*d^2]);print(a,"/",b," ",d," rank ",ellrank(E)[1..2]," torsion ",elltors(E)[1]))
