read("fixed-thue.gp");read("compose.gp");
j=9;a=-36*j^2;b=216*j^3*(210768-2*j^3+2*j);C=w77AllCoverData(a,b);print(["target",j,1,w77Cover(C[1],j,0)]);
F=145*x^4-592*x^3+1356*x^2+2912*x-4028;G=-97794*x^4-2502144*x^3+8574984*x^2-7769088*x+12962808;print(["target",9,3,w77Cover([F,[G/'y^2]],9,0)]);
