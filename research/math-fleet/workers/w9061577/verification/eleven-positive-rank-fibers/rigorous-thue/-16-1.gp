read("fixed-thue.gp");read("compose.gp");
j=-16;a=-36*j^2;b=216*j^3*(210768-2*j^3+2*j);C=w77AllCoverData(a,b);chart=C[1];
q=w77Cover(chart,-16,1);print(["integral-X",-16,1,q]);for(k=1,#q,print(["source",8782,-16,q[k],w77Source(8782,-16,q[k])]));
