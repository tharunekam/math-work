read("cofactor.gp");read("factor_data.gp");
bfactors=apply(decode,factorData[1]);squareCorrection=decode(factorData[2]);
if(T!=squareCorrection^2*prod(k=1,#bfactors,bfactors[k]),error("target factorization"));
ds=vector(#bfactors,k,idealnorm(nf,rnfdisc(nf,x^2-bfactors[k])[1]));
if(ds!=[576,1152,1296,2889,7056,36864,46953,97569,577536,880873,921744,3566313,33554432,37748736],error("relative discriminants"));
if(vecmin(vector(#bfactors,k,nfhilbert(nf,A,bfactors[k])))!=1,error("insoluble factor"));
print("EXACT MULTIPLICATIVE FACTORIZATION ",[#bfactors,ds]);print("RECIPROCAL TARGET NORM ",nfeltnorm(nf,A));
