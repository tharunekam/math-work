default(parisizemax,512000000);
default(parisize,32000000);
W(b,a,d)=[12*d/(b-a),36*d*(b+a)/(b-a)];
{check(m,n,p,u,k0,ax,ids)=
 my(s=Mod(u,p)+Mod(1,p)*x+O(x^9),d=s^3-1,E=ellinit([0,0,0,0,-432*d^2]),G=W(s,1,d));
 my(v=vector(3,i,my(T=ellmul(E,G,ids[i]));[(T[2]+36*d)/(6*T[1]),(T[2]-36*d)/(6*T[1])]));
 my(a=v[ax[1]],b=v[ax[2]],c=v[ax[3]],dd=b[2]^3-a[2]^3,e=c[2]^3-a[2]^3,E2=ellinit([0,0,0,0,-432*dd^2]));
 my(P=W(b[2],a[2],dd),Q=W(b[1],a[1],dd),T=elladd(E2,ellmul(E2,P,m),ellmul(E2,Q,n)),z=(T[2]-36*dd)/(6*T[1]),f=z^3+e);
 if(polcoef(f,0)!=0||polcoef(f,1)!=Mod(k0,p),error("bad derivative",[m,n,p,u,k0,ax,ids,f]));
}
axes=[[1,2,3],[1,3,2],[2,3,1]];
fams=[[-8,1,2],[9,1,-3]];
bounds=[[26,27,559],[24,24,216]];
{for(j=1,2,for(k=1,3,
 my(rows=readstr(Str("branch_",j-1,"_",k-1,".tsv")),used=Set([]),bound=bounds[j][k],maxp=0);
 for(i=1,#rows,
    my(v=eval(Str("[",strjoin(strsplit(rows[i]," "),","),"]")),m=v[1],n=v[2],p=v[3],norm=m^2+n^2);
    if(!isprime(p)||norm<=1||norm>bound||#Set([v[4],v[6],v[8]])!=3,error("invalid row",v));
    maxp=max(maxp,p);for(h=1,3,my(u=v[2*h+2],a=v[2*h+3]);if(u<0||u>=p||a<=0||a>=p,error("residue",v));check(m,n,p,u,a,axes[k],fams[j]));
    used=setunion(used,[[m,n]]);
 );
 my(expected=Set([]),b=sqrtint(bound));for(m=-b,b,for(n=-b,b,if(1<m^2+n^2&&m^2+n^2<=bound,expected=setunion(expected,[[m,n]]))));
 if(used!=expected||#used!=#rows,error("incomplete list",[j,k,#used,#expected]));
 print("family ",fams[j]," pair ",axes[k][1..2]," certified indices ",#rows," independent derivatives ",3*#rows," maximum prime ",maxp);
));}
quit;
