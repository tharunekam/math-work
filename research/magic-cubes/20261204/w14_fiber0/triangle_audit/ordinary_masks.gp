l=readstr("../../w14_constructive/weighted_rank4_model.tsv");d=eval(l[1]);pts=vector(7,i,eval(Str("[",strjoin(strsplit(l[i+1]," "),","),"]")));p0=pts[1];K=pts[4..7];
L=readstr("../../global_after6/high_incident_basis.log");
basis(b)={my(j=1,W=0);while(j<=#L&&!W,my(s=strsplit(L[j]," "));if(s[1]==Str("d",b),W=vector(4,i,my(k=8+3*(i-1),z=eval(s[k+2]));[4*eval(s[k])/z,8*eval(s[k+1])/z+4]));j++);W;};
ds=[39331,980317,191611];G=apply(basis,ds);
red(P,p)=if(P==[0]||denominator(P[1])%p==0,[0],P*Mod(1,p));
subgroup(C,S)={my(H=Set([[0]]));for(i=1,#S,my(T=S[i],n=ellorder(C,T),old=H);if(setsearch(old,lift(T)),next);for(j=1,n-1,my(R=ellmul(C,T,j));for(k=1,#old,H=setunion(H,[lift(elladd(C,R,old[k]))]))));H;};
proj(a,b,p)=if(b%p,lift(Mod(a,p)/b),if(a%p,p,p+1));
rat(z,b,p)=if(z==[0],1,proj(z[2]+36*b,z[2]-36*b,p));
hg(u,p)=if(u==p,[1,0],[u,1]);
{forprime(p=5,397,if(d%p==0,next);
my(J=vector(3,i,my(C=ellinit([0,0,0,0,-432*ds[i]^2],p),H=subgroup(C,apply(z->red(z,p),G[i])));Set(apply(z->rat(z,ds[i],p),H))));
my(E=ellinit([0,0,0,0,16*d^2],p),HH=subgroup(E,apply(z->red(z,p),K)),T=red(p0,p),wt=Set([p+1]),z0=setunion(J[3],[p+1]));
for(i=1,#HH,my(P=elladd(E,HH[i],T));wt=setunion(wt,[if(P==[0],p,proj(lift(P[2])+4*d,8*d,p))]));
my(hash=0,ct=0,rowbits=vector(#J[1]));
for(i=1,#J[1],for(j=1,#J[2],
 my(rr=hg(J[1][i],p),ss=hg(J[2][j],p),a=rr[1],b=rr[2],c=ss[1],e=ss[2]);
 my(z=proj(c*b,e*a,p),nm=(c*b)^3-(e*a)^3,dn=b^3*(c^3-e^3),h=proj(nm,dn,p),k=proj(nm*b^3,dn*a^3,p),ok=(setsearch(z0,z)!=0)&&(setsearch(wt,h)!=0)&&(setsearch(wt,k)!=0));
 rowbits[i]=2*rowbits[i]+ok;hash=(257*hash+ok)%2305843009213693951;ct+=ok));
if(ct/(#J[1]*#J[2])<.985,print(p," ",#J[1]," ",#J[2]," ",ct ," ",hash," ",strjoin(vector(#rowbits,i,Strprintf("%x",rowbits[i])),","))));}
quit;
