N6=nfinit(x^6+10*x^4-10*x^3+4*x+10);
N10=nfinit(x^10-5*x^8-100*x^7-235*x^6-300*x^5+405*x^4+1270*x^3-70*x^2-750*x-270);
print("FIELDS ",[N6.disc,N10.disc,N6.sign,N10.sign]);
for(i=1,4,my(l=[2,3,5,509][i]);print("THETA ",[l,vector(2,j,my(v=idealprimedec(if(j==1,N6,N10),l));vector(#v,h,[v[h].e,v[h].f]))]));
