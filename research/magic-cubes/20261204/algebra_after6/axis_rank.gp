default(parisizemax,768000000);
dbl(p)={my(a=p[1],b=p[2],q=a^3,s=b^3);[b*(2*q-s)/(q+s),a*(2*s-q)/(q+s)];};
P=[x,1];P4=dbl(dbl(P));P16=dbl(dbl(P4));LL=[1,P4[2],P16[2]];UU=[x,P4[1],P16[1]];
e0=ellinit([0,0,0,0,-432]);
{for(i=1,2,for(j=i+1,3,
  my(D=LL[j]^3-LL[i]^3,n=numerator(D),dn=denominator(D),ff=factor(n),df=factor(dn),F=pollead(n)/pollead(dn),simple=1);
  for(h=1,matsize(ff)[1],F*=(ff[h,1]/pollead(ff[h,1]))^(ff[h,2]%3));
  for(h=1,matsize(df)[1],F*=(df[h,1]/pollead(df[h,1]))^((-df[h,2])%3));
  print("axis=",i,j," deg ",poldegree(F)," squarefree ",poldegree(gcd(F,deriv(F)))==0," degree mod 3 ",poldegree(F)%3);
  if(poldegree(gcd(F,deriv(F))),next);
  forprime(p=7,110,
    if(p%3!=1||denominator(content(F))%p==0,next);
    my(f=F*Mod(1,p),N=poldegree(f));if(N!=poldegree(F)||poldegree(gcd(f,deriv(f)))!=0,next);
    my(ap=ellap(e0,p),mult=0);
    for(k=1,2,
       my(mx=ceil(k*N/3)-2,fpow=f^(k*(p-1)/3));
       for(e=0,2,
          my(ix=vector(floor((mx-e)/3)+1,i,e+3*(i-1)),h=#ix);
          if(h>0,my(mm=matrix(h,h,i,j,polcoef(fpow,p*(ix[i]+1)-1-ix[j])));mult+=valuation(charpoly(mm,'t),'t-Mod(ap,p))); 
       );
    );
    print("prime ",p," a ",ap," upper ",mult);
  );
));}
quit;
