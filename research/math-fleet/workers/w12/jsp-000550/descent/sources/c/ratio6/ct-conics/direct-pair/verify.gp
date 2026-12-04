read("direct-pair/forms.gp");
L=matrix(2,2,i,j,decode6(directMap[i][j]));gLeft=Polrev(apply(decode6,directForm1),bd);gRight=Polrev(apply(decode6,directForm2),bd);
if(!matdet(L),error("singular change of binary coordinates"));
moved=sum(i=0,4,polcoef(g304,i,bd)*(L[1,1]*bd+L[1,2])^i*(L[2,1]*bd+L[2,2])^(4-i))/matdet(L)^2;
if(gLeft!=moved||gRight!=gH,error("wrong direct targets"));
if(invq(gLeft)!=std||invq(gRight)!=std,error("invariants"));
print("VERIFIED DIRECT PAIR ",[poldegree(gLeft,bd),poldegree(gRight,bd),nfeltnorm(pairnf,matdet(L))!=0]);
