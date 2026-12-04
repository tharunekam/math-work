p=5;E=ellinit([0,0,0,0,-432],p);g=ellgroup(E,,1);if(g[2]!=[6],error("group"));G=g[3][1];
L=vector(6,k,if(k==1,-1,my(T=ellmul(E,G,k-1));lift((T[2]-36)/(6*T[1]))));
normv(v)=lift(Mod(1,5)*v/v[select(k->v[k]%5!=0,[1,2,3])[1]]);
V=Set(concat(concat(vector(5,i,vector(5,j,[1,i-1,j-1]))),concat(vector(5,j,[0,1,j-1]),[[0,0,1]])));
sup(v)=sum(i=1,3,if(v[i]%5,2^(i-1),0));
allow=vector(7,s,sum(i=1,#V,if(bitand(s,sup(V[i]))==sup(V[i]),2^(i-1),0)));
{M=Map();U=Map();tot=0;for(a=0,29,for(b=0,29,for(c=0,29,my(v=[a,b,c]);if(gcd(gcd(v),30)!=1,next);my(mask=0);tot++;
for(k=0,5,my(w=apply(j->L[1+(k*j)%6],v),J=select(j->w[j]==-1,[1,2,3]),I=select(j->v[j]%5==0,J));if(#I,mask=bitor(mask,allow[sum(s=1,#I,2^(I[s]-1))]);next);
if(#J,w=vector(3,i,if(setsearch(Set(J),i),lift(1/Mod(v[i],5)),0)),if(w==[0,0,0],w=v));my(n=normv(w));mask=bitor(mask,2^(setsearch(V,n)-1)));
my(val);if(!mapisdefined(M,mask,&val),val=0);mapput(M,mask,val+1);if(vecprod(v)%5!=0,if(!mapisdefined(U,mask,&val),val=0);mapput(U,mask,val+1)))));}
{foreach([M,U],m,my(c=0,s=0,V=Vec(m));for(i=1,#V,my(z=mapget(m,V[i]));s+=z;for(j=1,i-1,if(bitand(V[i],V[j])==0,c+=2*z*mapget(m,V[j]))));print("primitive triples ",s," masks ",#m," pairs ",s^2," impossible ",c));}
quit;
