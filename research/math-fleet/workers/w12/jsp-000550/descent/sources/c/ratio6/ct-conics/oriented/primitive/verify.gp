read("legendre.gp");read("primitive/data.gp");
T=matrix(3,3,i,j,decode(primitiveData[1][3*(i-1)+j]));
[h11,h12,h13,h22,h23,h33]=apply(decode,primitiveData[2]);H=[h11,h12,h13;h12,h22,h23;h13,h23,h33];
if(matdet(T)==0||H!=2*T~*matdiagonal([A,Bp,-A*Bp])*T,error("coordinate change"));
if(matdet(H)!=-2,error("determinant"));
cf=[h11/2,h12,h13,h22/2,h23,h33/2];if(vecmax(apply(a->denominator(nfalgtobasis(nf,a)),cf))!=1,error("non-integral conic"));
mx=vecmax(apply(a->vecmax(abs(nfalgtobasis(nf,a))),cf));if(mx!=3521,error("unexpected basis size"));
print("UNIT-DISCRIMINANT TERNARY ",[lift(matdet(H)),mx,nfeltnorm(nf,2*A*Bp*matdet(T))]);
