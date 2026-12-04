satG(p,n,l)={
 dOrig=Mod(1,p)*(9*x^6+192*x^5-600*x^3+192*x+1296);
 if(subst(hyperellcharpoly(dOrig),x,1)!=n,error("bad order"));
 my(c=0);while(c<p&&issquare(subst(dOrig,x,Mod(c,p))),c++);if(c==p,return(0));initEven(Mod(c,p));
 my(ts=[-1,1,-2,2,-1/2],zs=[39,33,12,60,285/8],G=concat(vector(5,i,rawMult(knownEven(Mod(ts[i],p),Mod(zs[i],p)),n/l)),[rawMult(infEven(),n/l)]),tab=Map(),j=1,R=[1,0],v);
 while(j<=6&&G[j]==[1,0],j++);if(j>6,return(0));
 for(i=0,l-1,mapput(tab,R,i);R=rawEven(R,G[j]));if(R!=[1,0],error("wrong torsion order"));
 my(w=vector(6,i,if(!mapisdefined(tab,G[i],&v),error("cyclic reduction failure"));v));return(w);
}
{
my(ls=[3,5,7,11,13,17,19,23,29,31],Ms=vector(#ls,i,matrix(6,0)));
for(r=1,#obsG,my(p=obsG[r][1],n=obsG[r][2]);for(i=1,#ls,my(l=ls[i]);if(matsize(Ms[i])[2]==6||valuation(n,l)!=1,next);my(w=satG(p,n,l));if(w==0,next);my(A=matconcat([Ms[i],w~]));if(matrank(Mod(A,l))>matsize(Ms[i])[2],Ms[i]=A;print("ROW ",[l,p,n,w]))));
print("SAT ",vector(#ls,i,[ls[i],matsize(Ms[i])[2]]));
}
