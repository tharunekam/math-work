default(parisizemax,768000000);
E=ellinit([0,0,0,0,-432*7387916188140397^2]);
C=ell2cover(E);
print("number of independent 2-covers ",#C);
for(j=1,#C,print("quartic ",j," ",C[j][1]));
fd=fileopen("dual_two_3_covers.gp","w");filewrite(fd,Str("C=",C,";"));fileclose(fd);
quit;
