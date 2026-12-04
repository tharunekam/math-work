test()={
 my(count=0,twists=Set([]),pr=Set([]),exception=0);
 for(a=2,16,for(b=1,a-1,
  if(gcd(a,b)!=1,next);
  my(f=factor(a^3-b^3),scale=prod(i=1,matsize(f)[1],f[i,1]^(f[i,2]\3)),d=(a^3-b^3)/scale^3,E=ellinit([0,0,0,0,-432*d^2]),U=a/scale,L=b/scale,P=[12*d/(U-L),36*d*(U+L)/(U-L)],ns=concat([-7..-1],[1..7]));
  if(ellorder(E,P),next);
  my(vals=vector(#ns,i,my(T=ellmul(E,P,ns[i]));(T[2]-36*d)/(6*T[1])));
  for(i=1,#ns,for(j=i+1,#ns,
   my(k=ns[i],l=ns[j],h=vals[i]^3-vals[j]^3);
   for(t=1,matsize(f)[1],my(p=f[t,1]);if(p<5||d%p,next);
    my(v=valuation(h,p),w=valuation(k^3-l^3,p)+3*valuation(L,p)-3*valuation(k*l,p));if(v!=w,error("incorrect local formula ",[a,b,k,l,p,v,w]));
    count++;twists=setunion(twists,[d]);pr=setunion(pr,[p]);if(valuation(k^3-l^3,p)>0,exception++);
   );
  ));
 ));
 print("exact valuation comparisons ",count," distinct twists ",#twists," primes ",pr," comparisons with p dividing k^3-l^3 ",exception);
};
test();
quit;
