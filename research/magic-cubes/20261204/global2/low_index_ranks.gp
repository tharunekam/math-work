tryAB(a,b)={my(d=a^3-b^3,E=ellinit([0,0,0,0,-432*d^2]),R=ellrank(E));print(a,"/",b," d=",d," rank bounds=",R[1..2]," torsion=",elltors(E)[1]);}
for(b=20,27,tryAB(b+1,b));
tryAB(7,3);
tryAB(19,8);
