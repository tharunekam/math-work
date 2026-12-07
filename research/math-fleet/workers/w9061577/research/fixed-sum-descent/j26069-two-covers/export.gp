default(parisizemax,2000000000);
read("fixed-thue.gp");read("compose.gp");
j=26069;t=6*j;N=210768;a=-t^2;b=t^3*(N-2*j^3+2*j);E=ellinit([a,b]);P=[56290583148,-13350221936269884];
if(!ellisoncurve(E,P),error("point")); print("Conductor and root number ",ellglobalred(E)[1]," ",ellrootno(E));
CC=w77AllCoverData(a,b);print("Covers ",#CC);if(#CC!=7,error("wrong two-Selmer count"));
w77Export(C,i)={my(R=C[1],c=content(R,1),sq=c/core(c),F=R/sq,S=subst(C[2][1]*'y^2,'y,1),L=denominator(S,1),G=L*S,B=L*sq);if(poldegree(F)!=4||denominator([F,G],1)!=1,error("invalid quartic"));print("DATA ",[i,vector(5,k,polcoef(F,k-1)),vector(5,k,polcoef(G,k-1)),B]);};
for(i=1,#CC,w77Export(CC[i],i));
print("COMPLETE seven nonneutral Kummer classes");
quit
