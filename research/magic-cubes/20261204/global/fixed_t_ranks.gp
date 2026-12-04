classify(m,n)={
    my(k=m^3+n^3,E=ellinit([0,0,0,0,-432*k^2]),R=ellrank(E));
    print(m," ",n," ",R[1]," ",R[2]," ",elltors(E)[1]);
};
for(m=2,12,for(n=1,m-1,if(gcd(m,n)==1,classify(m,n))))
