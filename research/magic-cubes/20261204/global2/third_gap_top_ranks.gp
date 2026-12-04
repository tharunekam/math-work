tryab(a,b)={my(d=a^3-b^3,E=ellinit([0,0,0,0,-432*d^2]));print(a," ",b," ",d," ",ellrank(E)[1..2]);};
for(b=20,37,tryab(b+1,b));
