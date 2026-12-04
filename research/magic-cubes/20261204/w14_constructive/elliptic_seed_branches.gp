\\ Find a certified simple zero away from u^3=1 at every nonunit index.
W(hi,lo,d)=[12*d/(hi-lo),36*d*(hi+lo)/(hi-lo)];
check(ax,ids,m,n,p,u,du)={
  my(s=Mod(u,p)+Mod(1,p)*x+O(x^9),d=s^3-1,E=ellinit([0,0,0,0,-432*d^2]),G=W(s,1,d));
  my(t=vector(3,i,my(R=ellmul(E,G,ids[i]));[(R[2]+36*d)/(6*R[1]),(R[2]-36*d)/(6*R[1])]));
  my(a=t[ax[1]],b=t[ax[2]],c=t[ax[3]],v=b[2]^3-a[2]^3,F=ellinit([0,0,0,0,-432*v^2]));
  my(P=W(b[2],a[2],v),Q=W(b[1],a[1],v),T=elladd(F,ellmul(F,P,m),ellmul(F,Q,n)));
  my(z=(T[2]-36*v)/(6*T[1]),rad=z^3+c[2]^3-a[2]^3);
  if(polcoef(rad,0)!=0||polcoef(rad,1)!=Mod(du,p),error("bad simple zero"));
};
test(ids,ax,bd,paths)={
  my(used=Set([]),nchecked=0,mx=0);
  foreach(paths,path,
    foreach(readstr(path),line,
      my(v=eval(Str("[",strjoin(strsplit(line," "),","),"]")),m=v[1],n=v[2],p=v[3],ok=0);
      if(!isprime(p)||m^2+n^2<=1||m^2+n^2>bd,error("invalid coefficient or prime"));
      for(j=1,(#v-3)\2,
        my(u=v[2*j+2],du=v[2*j+3]);
        if(u<0||u>=p||du<=0||du>=p,error("invalid local data"));
        if(Mod(u,p)^3==1,next);
        check(ax,ids,m,n,p,u,du);ok=1;break;
      );
      if(!ok||setsearch(used,[m,n]),error("missing good residue or duplicated index"));
      used=setunion(used,[[m,n]]);nchecked++;mx=max(mx,p);
    );
  );
  my(norm=Set([]),lim=sqrtint(bd));
  for(m=-lim,lim,for(n=-lim,lim,if(1<m^2+n^2&&m^2+n^2<=bd,norm=setunion(norm,[[m,n]]))));
  if(used!=norm,error("incomplete norm bound"));
  print("family ",ids," pair ",ax[1..2]," squared-norm cap ",bd," complete indices with simple zero off branch ",nchecked," largest prime ",mx);
};
test([-8,1,2],[2,3,1],560,["../global_after6/branch_0_2.tsv"]);
test([9,1,-3],[2,3,1],217,["../global_after6/branch_1_2.tsv"]);
test([-8,1,2],[1,2,3],26,["../global_after6/branch_0_0.tsv"]);
test([1,4,16],[1,2,3],124,["../highrank_after6/cubic_radical_roots.tsv","pure_1416.tsv"]);
quit;
