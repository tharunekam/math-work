hg=apply(z->if(#z,knownEven(z[1]/z[3],z[2]/z[3]^3),infEven()),cbasis);
for(i=1,#hg,for(j=i,#hg,my(A=if(i==j,hg[i],rawEven(hg[i],hg[j])));for(k=1,7,A=dblEven(A));my(X=primitiveRat(A));if(!#X,error("missing control Kummer coordinate"));print("HEIGHT BIT ",[i,j,logint(vecmax(apply(abs,X)),2)])));
