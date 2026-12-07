read("covers/fixed-thue.gp");read("covers/compose.gp");
j=-144;a=-36*j^2;b=216*j^3*(210768-2*j^3+2*j);C=w77AllCoverData(a,b);for(i=1,#C,w77Cover(C[i],j,0));
