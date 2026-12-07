default(parisizemax,1500000000);
read("fixed-thue.gp");read("compose.gp");read("export-all.gp");
J=-271;NN=8782;T=6*J;A=-T^2;B=T^3*(24*NN-2*J^3+2*J);
CC=w77AllCoverData(A,B);
for(i=1,#CC,w77Export(CC[i],i));
print("COMPLETE ",#CC);
quit
