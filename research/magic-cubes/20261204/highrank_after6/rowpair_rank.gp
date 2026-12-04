\\ Full cyclic cover over a good finite field. The constant in F is part of the twist.
default(parisizemax,1024000000);
default(parisize,64000000);
dbl(p)={my(a=p[1],b=p[2],q=a^3,s=b^3);[b*(2*q-s)/(q+s),a*(2*s-q)/(q+s)];};
pg4=dbl(dbl([t,1]));pg16=dbl(dbl(pg4));
v=(pg16[2]^3-1)/(pg16[2]^3-pg4[2]^3);
D=pg4[2]^3-1;n=numerator(D);bden=denominator(D);
nf=factor(n);df=factor(bden);F=pollead(n)/pollead(bden);
for(j=1,matsize(nf)[1],F*= (nf[j,1]/pollead(nf[j,1]))^(nf[j,2]%3));
for(j=1,matsize(df)[1],F*= (df[j,1]/pollead(df[j,1]))^((-df[j,2])%3));
print("squarefree model degree ",poldegree(F)," coefficient denominator ",denominator(content(F))," nonzero off exponent zero mod3 ",sum(i=0,poldegree(F),if(i%3 && polcoef(F,i),1,0)));
{forprime(p=7,109,
  if(p%3!=1||denominator(content(F))%p==0,next);
  my(f=Mod(1,p)*F,N=poldegree(f));
  if(N!=42||poldegree(gcd(f,deriv(f)))!=0,print("bad row gap p ",p);next);
  my(ap=ellap(ellinit([0,0,0,0,-432]),p),mp=matrix(2,3));
  for(k=1,2,
    my(maxj=k*(N/3)-2,fpow=f^(k*(p-1)/3));
    for(e=0,2,
      my(ix=vector(floor((maxj-e)/3)+1,i,e+3*(i-1)),h=#ix);
      my(mm=matrix(h,h,i,j,polcoef(fpow,p*(ix[i]+1)-1-ix[j])));
      my(ch=charpoly(mm));
      mp[k,e+1]=valuation(ch,x-Mod(ap,p));
    );
  );
  print("good p ",p," a(E0) ",ap," eig multiplicities ",mp," total ",sum(i=1,2,sum(j=1,3,mp[i,j])));
);}
quit;
