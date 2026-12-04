Splaces(z)={my(n=nfinit(z));return(concat([sum(i=1,2,n.sign[i])],vector(#s0,i,#idealprimedec(n,s0[i]))));}
pmarkcounts=Splaces(p45);ppaircounts=Splaces(pairpoly);pmatchcounts=Splaces(m15);
print("S=inf,2,3,5,509");
print("marked45 ",pmarkcounts," pair15 ",ppaircounts," matching15 ",pmatchcounts);
sc=pmarkcounts-ppaircounts-pmatchcounts+[1,1,1,1,1];print("residual S-unit dimensions ",sc," total ",vecsum(sc));
