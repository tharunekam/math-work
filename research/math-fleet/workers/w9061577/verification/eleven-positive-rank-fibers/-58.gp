read("fixed-thue.gp");read("compose.gp");
j=-58;a=-36*j^2;b=216*j^3*(210768-2*j^3+2*j);E=ellinit([a,b]);print(["rank",j,ellrank(E,1)]);C=w77AllCoverData(a,b);print(["cases",j,#C]);for(i=1,#C,print(["form",j,i,C[i][1],C[i][2],#polrootspadic(C[i][1],3,12)]));
