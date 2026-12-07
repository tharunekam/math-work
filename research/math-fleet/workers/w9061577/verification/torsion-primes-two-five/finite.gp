D=299856261311;
M=ellinit([0,0,1,0,-606917997770022329211367]);
P=[285979449,4773017430913];
if(!ellisoncurve(M,P),error("generator off curve"));
print("PARI ",version(),"; minimal coefficients ",M[1..5],"; P=",P);
forprime(p=2,5,if(p==3,next);ep=ellinit(M[1..5],p);pt=vector(2,i,Mod(P[i],p));print("p=",p," discriminant=",M.disc%p," card=",ellcard(ep)," P=",lift(pt)," order=",ellorder(ep,pt));for(x=0,p-1,ys=ellordinate(ep,Mod(x,p));for(j=1,#ys,po=[Mod(x,p),ys[j]];print("  affine ",[x,lift(ys[j])]," order=",ellorder(ep,po)))));
print("mod5 cubic values (t^3-t-210768)=",vector(5,i,((i-1)^3-(i-1)-210768)%5));
print("mod5 torsion-cubic values (w^3+3*w+3)=",vector(5,i,((i-1)^3+3*(i-1)+3)%5));
print("diagonal witness ",49953^3+(-27934)^3," = D * 7^3 = ",D*7^3);if(49953^3+(-27934)^3 != D*7^3,error("diagonal point"));
quit
