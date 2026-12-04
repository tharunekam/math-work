L=[226456877,1023254724,1426725294];U=[1009574597,1278295554,1576954824];a=L[2]^3-L[1]^3;b=L[3]^3-L[2]^3;c=a+b;
cubefree(g)={my(f=factor(g));prod(i=1,matsize(f)[1],f[i,1]^(f[i,2]%3));};
d=cubefree(a*b*c);h=sqrtnint(a*b*c/d,3);E=ellinit([0,0,0,0,16*d^2]);P(Z)={my(s=Z[1]/Z[2],t=Z[3]/Z[2],j=b*s^3/c);[-4*d*h*s*t/c,4*d*(2*j-1)];};
G=[P([1,1,1]),P(L),P(U)];if(vecmin(apply(Q->ellisoncurve(E,Q),G))!=1,error("bad lifts"));
print("parameter ",d," scale ",h);print("three points ",G);print("canonical height Gram ",ellheightmatrix(E,G));print("regulator ",matdet(ellheightmatrix(E,G)));print("torsion ",elltors(E));
print("fixed projective point difference classes ",factor(-8*d*a*b/c));
{my(mat=matrix(0,3));forprime(p=7,1300,if(d%p==0||p==5,next);my(K=ellinit([0,0,0,0,16*d^2],p),N=ellcard(K));if(valuation(N,5)!=1,next);
my(S=vector(3,i,if(denominator(G[i][1])%p==0,[0],ellmul(K,G[i]*Mod(1,p),N/5))),a=select(i->S[i]!=[0],[1..3]));if(!#a,next);
my(row=vector(3,i,lift(elllog(K,S[i],S[a[1]],5))),m1=matconcat([mat;Mat(row)]));
if(matrank(m1*Mod(1,5))>matsize(mat)[1],mat=m1;print("probe ",p," order ",N," line ",row));
if(matsize(mat)[1]==3,print("independence determinant modulo 5 ",lift(matdet(mat)*Mod(1,5)));break));}
quit;
