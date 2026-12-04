\\ Normalized rational scales for three rows from the full pure-sextic basis.
{
d=(27*t^6+1)/4; E=ellinit([0,0,0,0,-432*d^2]);
l1=(3*t^3-1)/2;u1=(3*t^3+1)/2;l2=(1-9*t^3)/(6*t);u2=(1+9*t^3)/(6*t);
P=[12*d/(u1-l1),36*d*(u1+l1)/(u1-l1)];Q=[12*d/(u2-l2),36*d*(u2+l2)/(u2-l2)];
cap=eval(getenv("SEXTIC_CAP"));points=List();f=List();
for(i=-cap,cap,for(j=-cap,cap,if(i||j,my(G=elladd(E,ellmul(E,P,i),ellmul(E,Q,j)));listput(points,[i,j]);listput(f,(G[2]-36*d)/(6*G[1])))));
n=#f;M=Map();
for(i=1,n,for(j=1,n,if(i!=j,my(r=f[i]/f[j],s);if(!mapisdefined(M,r,&s),s=[]);mapput(M,r,concat(s,[[i,j]])))));
v=Vec(M);big=0;for(i=1,#v,my(s=mapget(M,v[i]));big=max(big,#s);if(#s>=3,print("generic equality ",s)));
print("cap ",cap," functions ",n," largest generic ratio group ",big);
rat=Map();nf=0;ident=0;seen=Map();
for(i=1,n,for(j=i,n,for(k=i+1,n,if(k==j,next);for(l=k,n,if(l==j,next);my(F=numerator(f[i]*f[j]-f[k]*f[l]));if(!F,ident++;next);nf++;
 my(F=F/content(F));if(pollead(F)<0,F=-F);if(mapisdefined(seen,F),next);mapput(seen,F,1);
 my(V=nfroots(,F));for(m=1,#V,if(V[m]>0,mapput(rat,V[m],1)))))));
print("product equations nonzero ",nf," identically zero ",ident," distinct nonzero polynomials ",#Vec(seen)," positive rational candidate parameters ",Vec(rat));
}
quit;
