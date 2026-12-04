E=ellinit([0,0,0,0,-1728]);R=ellrank(E);T=elltors(E);print("E_2 rank ",R," torsion ",T);if(R[2]!=0||T[1]!=2,error("endpoint"));quit;
