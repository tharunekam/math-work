read("fixed-thue.gp");read("compose.gp");
F=145*x^4-592*x^3+1356*x^2+2912*x-4028;G=-97794*x^4-2502144*x^3+8574984*x^2-7769088*x+12962808;chart=[F,[G/'y^2]];
q=w77Cover(chart,9,1);print(["integral-X",9,3,q]);for(k=1,#q,print(["source",8782,9,q[k],w77Source(8782,9,q[k])]));
