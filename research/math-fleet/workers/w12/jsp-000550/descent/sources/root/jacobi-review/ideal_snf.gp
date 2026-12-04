\\ Quadratic integer ring Z[w], w^2=-5. H is an ideal HNF.
rowsj(M)=vector(matsize(M)[1],i,Vec(M[i,]));
for(n=1,3,if(n%2,for(r=1,21,if(r%2,for(a=0,r-1,if((a^2+5)%r==0,my(H=[n*r,n*a;0,n],S=matsnf(H,1));if(S[1]*H*S[2]!=S[3],error("Smith identity"));print("SNF ",[n,r,a,rowsj(S[1]),rowsj(S[2]),rowsj(S[3])])))))));
