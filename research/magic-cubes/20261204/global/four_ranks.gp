report(m,n)={forstep(r=-2,2,4,my(A=(2+r)*n^3-4*m^3,E=ellinit([3*r*n,0,2*A,0,0]),R=ellrank(E));print(m,"/",n," r=",r," model=",ellminimalmodel(E)[1..5]," rank=",R[1..2]," tors=",elltors(E)[2]))};
report(1,6);report(6,1);report(1,7);report(7,1);report(2,15);report(15,2);
