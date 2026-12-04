s=readstr("../opposite.gp");for(i=1,7,eval(s[i]));
E=ellinit([0,0,0,0,-432*d^2]);A=p;B=q;
Ind=[[-3,-2],[-2,-3],[0,1],[0,2],[1,-1],[1,0],[1,1]];S=vector(#Ind,i,row(elladd(E,ellmul(E,A,Ind[i][1]),ellmul(E,B,Ind[i][2]))));
for(i=1,7,for(j=1,2,print("pol ",i," ",j," ",Vec(numerator(S[i][j]))," ",Vec(denominator(S[i][j])))));
h(v)=max(poldegree(numerator(v)),poldegree(denominator(v)));
supp(v)={my(z=numerator(v)*denominator(v));z/gcd(z,deriv(z));};
Z=matrix(7,7,i,j,S[i][1]^3-S[j][1]^3);radm=matrix(7,7);eig=matrix(7,7);
{for(i=1,7,for(j=i+1,7,my(D=Z[i,j],v=numerator(D)*denominator(D),m=model(D),ec=ellinit([0,0,0,0,-432*D^2]),P=W(S[i][1],S[j][1],D),Q=W(S[i][2],S[j][2],D),ds=apply(z->h(z[2]/(36*D)),[P,Q,elladd(ec,P,Q)]));
radm[i,j]=radm[j,i]=m[2]*m[3];eig[i,j]=eig[j,i]=3*(min(ds[1],ds[2])-abs(ds[3]-ds[1]-ds[2])/2)));}
{for(i=1,7,for(j=i+1,7,for(k=j+1,7,my(inds=[i,j,k],lb=[eig[i,j],eig[i,k],eig[j,k]],mx=vecmax(lb,&ix),u,v,w);
if(ix==1,u=i;v=j;w=k,if(ix==2,u=i;v=k;w=j,u=j;v=k;w=i));
my(D=Z[u,v],A0=Z[v,w],B0=Z[u,w],br=lcm(radm[u,v],lcm(radm[v,w],radm[u,w])),bad=lcm(supp(A0/D),supp(B0/D)),sr=poldegree(gcd(br,bad)),su=poldegree(bad)-sr,N=poldegree(br),rin=0,din=0);
foreach([A0,B0,D],v0,if((poldegree(numerator(v0))-poldegree(denominator(v0)))%3,rin=1));foreach([A0/D,B0/D],v0,if(poldegree(numerator(v0))!=poldegree(denominator(v0)),din=1));N+=rin;sr+=rin*din;su+=(1-rin)*din;
my(ra=h(A0/D),bound=9*(-1+N+su+sr/3)-ra);print("triple ",u," ",v," ",w," ",N," ",sr," ",su," ",ra," ",mx," ",floor(bound/mx)) )));}
quit;
