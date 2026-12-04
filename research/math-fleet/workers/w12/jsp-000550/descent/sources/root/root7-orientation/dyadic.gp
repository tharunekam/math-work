En=nfinit(p45);ep=idealprimedec(nf2,2)[1];eun=nfbasistoalg(nf2,ep[2]);eb=idealstar(nf2,idealpow(nf2,ep,13),2);es=idealprimedec(En,2);em=[0, 205044, 655672, 1147360, 1613868, 1802456, 2220248, 2670868, 2875872, 3170616, 3359180, 3825664, 4489392, 4694084, 5144968, 5570896, 6037660, 6226024, 6643816, 7094692, 7299408, 7659912, 7848316, 8315056, 8404992, 9003468, 9060664, 9552352, 9625876, 10207448, 10592472, 10649644, 11248096, 11542840, 12124404, 12197888, 12894384, 13492604, 13549960, 13975888, 14049700, 14631016, 15016040, 15073436, 15671632, 16032136, 16613444, 16687280];em=concat(em,[6701212]);
edata(p)={my(b=idealstar(En,idealpow(En,p,2*p[3]+1),1,2));return([p,nfbasistoalg(En,p[2]),b,select(i->!(b.cyc[i]%2),[1..#b.cyc])]);}
Eds=vector(#es,i,edata(es[i]));
echar(v,d)={my(p=d[1],n=idealval(En,v,p),L=ideallog(En,v/d[2]^n,d[3]));return(n%2+2*rowmask(vector(#d[4],i,L[d[4][i]]%2)))}
eglob=vector(#Eds,j,vector(24,k,echar(Vkn[k],Eds[j])));
egen=vector(#em,h,vector(#Eds,j,my(w=0);for(k=1,24,if(bittest(em[h],k-1),w=bitxor(w,eglob[j][k])));w));
ecompact(v)={my(d=nfalgtobasis(nf2,v),w=valuation(denominator(d),2),c=2^w*d);return(nfbasistoalg(nf2,Col(vector(#c,i,lift(Mod(c[i],2^34)))))/2^w);}
eroot(V)={my(n=idealval(nf2,V,ep));if(n%2,return([]));my(A=V/eun^n,u=ideallog(nf2,A,eb),r=1);
 for(i=1,#u,if(u[i]%2,return([]));r*=nfbasistoalg(nf2,eb.gen[i])^(u[i]/2));
 r*=eun^(n/2);
 my(d=idealval(nf2,r^2-V,ep));if(d<13+n,error("insufficient initial root ",[n,d]));
 for(k=1,8,if(d>=n+85,break);r=ecompact((r+V/r)/2);d=idealval(nf2,r^2-V,ep));
 if(d<n+85,error("Newton failure"));r=ecompact(r);return([r,idealval(nf2,r^2-V,ep)]);}

etest2(t,z,h)={my(epE=ep.e,A=(9*t-theta2)/(18-theta2),er0=epE*h-idealval(nf2,18-theta2,ep),rat=[1,-1,5,-5,2,-2,10,-10],out=List());
for(i=1,#rat,my(c=rat[i],V=c*A,n=idealval(nf2,V,ep),err=er0+epE*valuation(c,2),W=n/2);
if(err<=n+2*epE,error("uncertain squareclasses"));
my(rv=eroot(V));if(!#rv,next);
my(e=min(err,rv[2])-n-epE,ku=ceil(e/epE),nh=nfeltnorm(nf2,rv[1]),zp=30*nh/c^3,hz=min(h,ku+valuation(zp,2)));
if(hz<3,error("insufficient signed precision"));
my(sol=select(i->valuation(i*z-zp,2)>=hz,[1,-1]));
listput(out,[c,hz,sol, lift(Mod(zp,2^hz))]));
print("DYSIGN ",[t,z,Vec(out)]);}
for(i=1,#dys,my(u=dys[i]);etest2(u[1],u[2],8));
