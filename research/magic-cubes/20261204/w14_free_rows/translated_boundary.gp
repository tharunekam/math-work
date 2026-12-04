w='w;
D=1-x^3;Z=3*x*(x^6-x^3+1);H=x^9+3*x^6-6*x^3+1;K=x^9-6*x^6+3*x^3+1;
get(z)=Z^3*w^3-3*Z*K^2*w^2+3*D*Z^2*K*w+H^3*z-D*K^3;
{for(j=1,2,
 my(F=get(if(j==1,8*w^3-6*w^2,8-6*w)),cap=if(j==1,5,7),lim=if(j==1,25/24,48/49),iv=if(j==1,[1,lim],[lim,1]),A=factor(poldisc(F,x)));
 if(pollead(F,x)!=1,error("non-monic"));
 for(i=1,matsize(A)[1],if(A[i,1]!=w-1&&polsturm(A[i,1],iv)!=0,error("critical value")));
 if(polsturm(subst(F,w,lim)),error("real branch persists"));
 print("boundary ",j," interval ",iv," zero real roots throughout interior and outer endpoint");
 for(k=2,cap-1,
   my(f=subst(F,w,if(j==1,k^2/(k^2-1),(k^2-1)/k^2)), cert=0);
   if(!polisirreducible(f),error("reducible ",j,k));
   forprime(p=7,1500,if(denominator(content(f))%p==0,next);
     my(M=factor(f*Mod(1,p)),deg=vector(matsize(M)[1],i,poldegree(M[i,1])));
     if(vecmax(M[,2])>1,next);
     if(vecsum(vector(#deg,i,deg[i]>15&&isprime(deg[i]))),print(" K ",k," irreducible degree ",poldegree(f)," mod ",p," factor degrees ",vecsort(deg));cert=1;break));
   if(!cert,error("no prime certificate"));
 );
);}
quit;
