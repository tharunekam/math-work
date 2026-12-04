tryN(n)={
    my(a=n+1,d=a^3-n^3,E=ellinit([0,0,0,0,-432*d^2]),R=ellrank(E));
    print(n," ",d," ",R[1..2]," ",elltors(E)[1]);
};
for(n=10000,10006,tryN(n))
