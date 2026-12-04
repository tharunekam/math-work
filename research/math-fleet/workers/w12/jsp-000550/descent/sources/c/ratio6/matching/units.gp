\\ Independently check the supplied integral squareclass representatives. They were
\\ discovered by reducing the S-unit group modulo squares and shortening the result.
unit6=vector(#shortClasses6,i,nfbasistoalg(nfM,Col(shortClasses6[i])));if(#unit6!=36,error("wrong count"));
row6(v)=sum(i=1,#v,v[i]*2^(i-1));
prSupp6=Set(concat(vector(#unit6,i,Vec(factor(abs(numerator(nfeltnorm(nfM,unit6[i]))*denominator(nfalgtobasis(nfM,unit6[i]))))[,1]))));

{for(i=1,#prSupp6,my(p=prSupp6[i]);if(!setsearch(sP,p),my(ws=idealprimedec(nfM,p));for(j=1,#unit6,for(k=1,#ws,if(idealval(nfM,unit6[j],ws[k])%2,error("odd outside S"))))));}
nr6=vector(#unit6,i,nfeltnorm(nfM,unit6[i]));nmat6=matrix(7,#unit6,k,i,if(k==1,nr6[i]<0,valuation(nr6[i],sP[k-1])%2));
if(matrank(Mod(nmat6,2))!=7,error("norm parity rank"));
chmat6=matrix(0,#unit6);rows6=List();
{forprime(p=11,12000,if(setsearch(prSupp6,p)||poldisc(fnM)%p==0,next);my(rs=polrootsmod(fnM,p));for(k=1,#rs,my(c=vector(#unit6,j,!issquare(subst(lift(unit6[j]),x,rs[k]))),N=matconcat([chmat6;Mat(c)]));if(matrank(Mod(N,2))>matsize(chmat6)[1],chmat6=N;listput(rows6,[p,lift(rs[k]),row6(c)])));if(matsize(chmat6)[1]==#unit6,break));}
if(matsize(chmat6)[1]!=36,error("S-unit independence"));
jker6=lift(matker(Mod(nmat6,2)));
print("MATCHING SQUARECLASSES ",[36,matsize(jker6)[2],prSupp6]);
print("MATCHING INDEPENDENCE ",Vec(rows6));
print("RATIONAL NORM ROWS ",vector(7,i,row6(Vec(nmat6[i,]))));
VV6=vector(#unit6,j,my(u=Mod(subst(lift(unit6[j]),x,relM),rr6));rnfeltreltoabs(rrnf,u*norm(u)));
if(VV6[36]!=1,error("rational -1 must transfer to a square"));
