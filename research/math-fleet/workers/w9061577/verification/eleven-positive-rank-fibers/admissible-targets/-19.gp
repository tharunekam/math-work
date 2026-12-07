read("fixed-thue.gp");read("compose.gp");
j=-19;a=-36*j^2;b=216*j^3*(210768-2*j^3+2*j);C=w77AllCoverData(a,b);print(["target",j,1,w77Cover(C[1],j,0)]);
