\\ Sample exact rational pairs ([P+Q−K_C], its double) in canonical original Kummer coordinates.
dOrig=9*x^6+64*x^5-200*x^3+64*x+144;initEven(3);
DJ(t)=9*t^6+64*t^5-200*t^3+64*t+144;
ptlist=List();
for(v=1,40,for(u=-50,50,if(gcd(u,v)==1&&u!=3*v,my(z,t=u/v);if(issquare(DJ(t),&z),listput(ptlist,[t,z]);listput(ptlist,[t,-z])))));
pp=Vec(ptlist);
getk(A)={
 my(U=A[1],V=A[2],d=polcoef(U,1),e=polcoef(U,0),a=polcoef(V,0),b=polcoef(V,1));
 if(poldegree(U)!=2||polcoef(U,2)!=1||!e,return([]));
 if(rmodEven(V^2-fEven,U)!=0,error("invalid rational Mumford representation"));
 my(T=6-d/e,N=9-3*d/e+1/e,Z=(a^2-a*b*d+b^2*e)/e^3);
 if(T^2==4*N,return([]));
 my(F0=288+64*T-200*T*N+64*T*N^2+18*N^3,X=[1,T,N,(F0-2*Z)/(T^2-4*N)]);
 my(nums=denominator(X)*X);return(nums/gcd(nums));
}
{
 for(i=1,#pp,for(j=1,i-1,if(pp[i][1]!=pp[j][1],
  my(s=1/(pp[i][1]-3),t=1/(pp[j][1]-3),A=pairEven(s,s^3*pp[i][2],t,t^3*pp[j][2],0),x1=getk(A),x2=[]);
  iferr(x2=getk(dblEven(A)),err,x2=[]);
  if(#x1&&#x2,print("SAMPLE ",[x1,x2])))));
}
