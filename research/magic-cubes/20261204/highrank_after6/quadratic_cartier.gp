\\ Full cyclic cover over a good finite field. The constant in F is part of the twist.
default(parisizemax,1024000000);
default(parisize,64000000);
dbl(p)={my(a=p[1],b=p[2],q=a^3,s=b^3);[b*(2*q-s)/(q+s),a*(2*s-q)/(q+s)];};
pg4=dbl(dbl([t,1]));pg16=dbl(dbl(pg4));
v=(pg16[2]^3-1)/(pg16[2]^3-pg4[2]^3);
D=v*(1-v);n=numerator(D);bden=denominator(D);
nf=factor(n);df=factor(bden);F=pollead(n)/pollead(bden);
for(j=1,matsize(nf)[1],F*= (nf[j,1]/pollead(nf[j,1]))^(nf[j,2]%3));
for(j=1,matsize(df)[1],F*= (df[j,1]/pollead(df[j,1]))^((-df[j,2])%3));
natural=[t,t-1,t+1,t*(t-1),t*(t+1),(t-1)*(t+1),t^2+1,t^2+t+1,t^2-t+1];
{forprime(p=19,43,if(p%3!=1,next);
  my(f=Mod(1,p)*F,N=poldegree(f),ap=ellap(ellinit([0,0,0,0,16]),p));
  if(N!=1350||poldegree(gcd(f,deriv(f)))!=0,next);
  my(fk=vector(2,k,f^(k*((p-1)/3))));
  for(l=1,#natural,
    my(h=natural[l]*Mod(1,p),res=matrix(2,2));
    if(poldegree(h)!=poldegree(natural[l])||poldegree(gcd(h,deriv(h)))||poldegree(gcd(h,f)),print("collision ",p," ",l," ",natural[l]);next);
    my(he=h^((p-1)/2));
    for(k=1,2,
      my(n=k*450,prod=he*fk[k]);
      my(m=matrix(n,n,i,j,polcoef(prod,p*i-j)));
      for(e=1,2,
        my(a=if(e==1,ap,-ap),s=m-a*matid(n));
        res[k,e]=n-matrank(s);
      );
    );
    print("p ",p," h ",l," polynomial ",natural[l]," ap ",ap," nullities [positive,negative] ",res);
  );
);}
quit;
