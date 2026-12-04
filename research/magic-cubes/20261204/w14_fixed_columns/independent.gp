{support(c,i)=my(a=c[(i%3)+1],b=c[((i+1)%3)+1],F=factor(gcd(a,b)),out=Set([]));for(j=1,matsize(F)[1],my(p=F[j,1]);if(p%3!=1||valuation(a,p)!=valuation(b,p),next);my(g=znprimroot(p));for(k=0,2,my(d=g^k,C=ellinit([0,0,0,0,-432*d^2],p),h=ellcard(C));out=setunion(out,Set(select(z->z>12,divisors(h/3))))));out;}
{indices(c)=my(a=vector(3,i,support(c,i)),U=Set([1..12]));foreach(a,s,foreach(s,m,U=setunion(U,Set(divisors(m)))));my(L=List());foreach(U,h,foreach(U,j,foreach(U,k,my(v=[h,j,k]);if(#Set(v)!=3||gcd(v)!=1,next);my(pass=1);for(i=1,3,my(n=v[i]);if(n<=12||setsearch(a[i],n),next);if(v[(i%3)+1]%n&&v[((i+1)%3)+1]%n,pass=0));if(pass,foreach([1,-1],s,foreach([1,-1],t,listput(L,[h,s*j,t*k])))))));Vec(L);}
{torsionlogs(c,q)=my(E=ellinit([0,0,0,0,-432],q),g=ellgroup(E,,1),G=g[3][1],v=vector(q,k,-1),R=q+1);if(g[2]!=[R],error("noncyclic"));for(j=1,q,my(T=ellmul(E,G,j));if(T[1]==0,error("inert flex"));my(l=lift((T[2]-36)/(6*T[1])));if(v[l+1]!=-1,error("duplicate lower"));v[l+1]=j);if(vecmin(v)<0,error("missing lower"));vector(q-1,k,vector(3,j,v[1+(k*c[j])%q]));}
{viable(c,v,q,ks)=my(R=q+1);if(vecmin(apply(z->z%q,v))==0,return(1));
my(w=vector(3,i,c[i]*v[i]%q));if(#Set(w)==1,return(1));
if(#Set(apply(z->z%3,v))==1&&v[1]%3&&((v[1]*c[2]-v[2]*c[1])%q)==0&&((v[1]*c[3]-v[3]*c[1])%q)==0,return(1));
foreach(ks,k,if((v[1]*k[2]-v[2]*k[1])%R==0&&(v[1]*k[3]-v[3]*k[1])%R==0&&(v[2]*k[3]-v[3]*k[2])%R==0,return(1)));0;}
{l=readstr("columns.tsv");for(h=1,#l,my(s=strsplit(l[h]," "),c=vector(3,j,eval(s[j+2])));c=c/gcd(c);my(v=indices(c));print("column ",s[1]," ",s[2]," group-order superset signed triples ",#v);forprime(q=5,200,if(q%3!=2||vecprod(c)%q==0,next);my(ks=torsionlogs(c,q));v=select(w->viable(c,w,q,ks),v);print("q ",q," count ",#v);if(!#v,break));if(#v,error("survivors")));}
quit;
