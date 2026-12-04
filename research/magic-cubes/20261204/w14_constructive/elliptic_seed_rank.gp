\\ Reproduce the arithmetic inputs for the three primitive moving-seed strips.
read("../global2/section_functions.gp");

cube_model(F)={
  my(n=numerator(F),q=denominator(F),r=[1,1],c=pollead(n)/pollead(q));
  foreach([[n,1],[q,-1]],v,
    my(f=factor(v[1]));
    for(i=1,matsize(f)[1],
      my(e=(v[2]*f[i,2])%3);
      if(e,r[e]*=(f[i,1]/pollead(f[i,1])));
    );
  );
  [c,r[1],r[2]];
};

rank_bound(dat,p)={
  my(c=dat[1],a=dat[2],b=dat[3]);
  if((denominator(c)*numerator(c)*denominator(content(a))*denominator(content(b)))%p==0,return(-1));
  my(f=a*Mod(1,p),g=b*Mod(1,p),ab=f*g,n=poldegree(a)+2*poldegree(b));
  if(poldegree(f)!=poldegree(a)||poldegree(g)!=poldegree(b)||poldegree(gcd(ab,deriv(ab)))!=0,return(-1));
  my(tr=ellap(ellinit([0,0,0,0,-432]),p),out=0);
  if(tr%p==0,error("nonordinary prime"));
  for(k=1,2,
    my(h=ceil(k*n/3)-1-if(k==2,poldegree(b),0));
    my(fp=Mod(c,p)^(k*(p-1)/3)*f^(k*(p-1)/3)*g^(((2*k)%3)*(p-1)/3));
    if(h>0,my(M=matrix(h,h,i,j,polcoef(fp,p*i-j)));out+=valuation(charpoly(M,'v),'v-Mod(tr,p)));
  );
  out;
};

go(ids,ij,ds,expected,globalS)={
 my(G=W(x,-1,x^3-1),i=ij[1],j=ij[2]);
 my(L=vector(3,k,roots(mul(G,ids[k]),x^3-1)[1]),D=L[j]^3-L[i]^3,orig=cube_model(D));
 if(poldegree(gcd(orig[2]*orig[3],x^3-1))!=0,error("branch intersections"));
 print("family ",ids," pair ",ij," good at u^3=1; base branch degree ",poldegree(orig[2]*orig[3]));
 for(e=1,2,
   my(dat=cube_model(D*(x^3-1)^e),r=dat[2]*dat[3],first=vector(#ds));
   if(globalS,
     my(dis=poldisc(r),bad=6*abs(numerator(dis)*denominator(dis)*numerator(dat[1])*denominator(dat[1])*denominator(content(r))));
     if(Set(factor(bad)[,1]~)!=[2,3,7],error("bad support ",bad));
     print("  exponent ",e," branch degrees ",[poldegree(dat[2]),poldegree(dat[3])]," c ",dat[1]," discriminant ",factor(dis));
   );
   forprime(p=7,83,
     if(p%3!=1,next);
     my(cache=Map());
     for(k=1,#ds,
       if(first[k]||ds[k]%p==0,next);
       my(z=lift(Mod(ds[k],p)^((p-1)/3)),h);
       if(!mapisdefined(cache,z,&h),h=rank_bound([dat[1]/ds[k]^e,dat[2],dat[3]],p);mapput(cache,z,h));
       if(h==0,first[k]=p);
     );
     if(vecmin(first)>0,break);
   );
   my(un=select(i->first[i]==0,[1..#ds]));
   if(vector(#un,t,ds[un[t]])!=expected[e],error("wrong exception list"));
   print("  d with zero multiplicity certificates ",vector(#ds,k,[ds[k],first[k]]));
 );
};

ds=vecsort(vector(27,i,2^((i-1)%3)*3^(((i-1)\3)%3)*7^((i-1)\9)));
go([-8,1,2],[2,3],ds,[[1],[7]],1);
go([9,1,-3],[2,3],ds,[[1],[]],1);
go([1,4,16],[1,2],ds,[[1],[]],1);
go([-8,1,2],[1,2],[7],[[],[]],0);
quit;
