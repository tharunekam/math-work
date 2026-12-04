\\ Independent local derivatives using truncated formal series over F_p and
\\ PARI native elliptic multiplication, rather than differences modulo p².
default(parisizemax,512000000);
default(parisize,32000000);
dbl(P)={my(a=P[1],b=P[2],q=a^3,s=b^3);[b*(2*q-s)/(q+s),a*(2*s-q)/(q+s)];};
wp(P,d)={my(x=P[1],y=P[2]);[12*d/(x+y),36*d*(x-y)/(x+y)];};
{check(m,n,p,u,k0,ax)=
  my(s=Mod(u,p)+Mod(1,p)*x+O(x^8),P1=[s,1],P4=dbl(dbl(P1)),P16=dbl(dbl(P4)),rr=[P1,P4,P16]);
  my(a=rr[ax[1]],b=rr[ax[2]],c=rr[ax[3]],d=b[2]^3-a[2]^3,e=c[2]^3-a[2]^3);
  my(E=ellinit([0,0,0,0,-432*d^2]),g=wp([b[2],-a[2]],d),h=wp([b[1],-a[1]],d));
  my(T=elladd(E,ellmul(E,g,m),ellmul(E,h,n)),z=(T[2]-36*d)/(6*T[1]),f=z^3+e);
  if(polcoef(f,0)!=0||polcoef(f,1)!=Mod(k0,p),error("bad derivative",[m,n,p,u,k0,ax,f]));
}
paths=["cubic_radical_roots.tsv","cubic_radical_roots_1_16.tsv","cubic_radical_roots_4_16.tsv"];
axes=[[1,2,3],[1,3,2],[2,3,1]];
{for(l=1,3,
  my(rows=readstr(paths[l]),used=Set([]),bound=if(l==1,124,10));
  for(i=1,#rows,
    my(v=eval(Str("[",strjoin(strsplit(rows[i]," "),","),"]")),m=v[1],n=v[2],p=v[3]);
    if(!isprime(p)||m*n==0||m^2+n^2>bound||#Set([v[4],v[6],v[8]])!=3,error("invalid row",v));
    for(j=1,3,
      my(u=v[2*j+2],a=v[2*j+3]);
      if(u<0||u>=p||a<=0||a>=p,error("residue outside bounds",v));
      check(m,n,p,u,a,axes[l]);
    );
    used=setunion(used,[[m,n]]);
  );
  my(expected=Set([]));
  for(m=-11,11,for(n=-11,11,if(m*n&&m^2+n^2<=bound,expected=setunion(expected,[[m,n]]))));
  if(used!=expected||#used!=#rows,error("incomplete coefficient coverage"));
  print("row pair ",axes[l][1],",",axes[l][2]," certified indices ",#rows," independent formal-series derivatives ",3*#rows);
);}
quit;
