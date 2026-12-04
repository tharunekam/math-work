\\ No BNF computation. F9 pivot elements, theta43v and squareclass witness
\\ are supplied by the fixed producer receipts and parsed by the driver.
P6=x^6-6*x^4-6*x^3+54*x^2-12*x+14;
F9=y^9+23*y^8+143*y^7-279*y^6-4420*y^5-1524*y^4+56048*y^3+105968*y^2+47296*y+2880;
P18=subst(F9,y,y^2); KS=nfinit(P6); FS=nfinit(F9); MS=nfinit(P18);
S=[2,3,5,7,181]; SP=concat(vector(5,i,idealprimedec(FS,S[i])));
sn=select(pr -> !nfislocalpower(FS,pr,-5,2),SP);
if(#SP!=18 || #sn!=3 || FS.sign!=[3,3] || MS.sign!=[0,9],error("local degree mismatch"));
if(abs(MS.disc/FS.disc^2)!=80,error("bad discriminant ratio"));
if(!#nfroots(MS,varhigher("sqrt5",y)^2+5),error("M missing sqrt minus five"));
print("DISCS ",[FS.disc,MS.disc]);
print("SPLITTING ",[#SP,#sn,33,vector(3,i,[sn[i].p,sn[i].e,sn[i].f])]);
umat=matrix(6,5);
{
for(i=1,5,
 my(a=Mod(pivotpol[i],F9),ids=idealfactor(FS,a));
 for(j=1,matsize(ids)[1],if(!setsearch(S,ids[j,1].p),error("not an S-unit")));
 umat[,i]=concat(vector(3,j,nfeltsign(FS,a)[j]<0),vector(3,j,nfhilbert(FS,a,-5,sn[j])<0))~);
print("COLUMNS ",vector(5,i,Vec(umat[,i])));
if(matrank(Mod(umat,2))!=5,error("insufficient witnessed norm index"));
}
\\ Geometric model and Kummer algebra.
si=-(27*(theta43v/27)^3+32*(theta43v/27)^2-56*(theta43v/27)-4)/(20*(theta43v/27)^2-8*(theta43v/27)-16);
if(si^2!=-5,error("incorrect base generator"));
t=varhigher("h",x); hb=t^3+(32-20*si)*t^2+(-1512+216*si)*t+(-2916+11664*si);
h0=subst(hb,t,theta43v);h1=subst(deriv(hb,t),t,theta43v);h2=3*theta43v+32-20*si;
disc1=16*h0^2*poldisc(hb,t);
if(disc1!=ellinit([0,h1,0,h0*h2,h0^2],KS).disc,error("discriminant identity"));
checkS(a)={my(f=idealfactor(KS,a));for(i=1,matsize(f)[1],if(!setsearch(S,f[i,1].p),error("outside S")));return(factor(abs(norm(a))));}
dg=checkS(disc1);ud=checkS(delta);
if(delta*scale43^2!=d0,e=error("invalid twist scaling"));
print("NORMDISC ",Mat(dg));print("TWIST ",Mat(ud));
c6=t^3+d0*h1*t^2+d0^2*h0*h2*t+d0^3*h0^2;
if(#nfroots(KS,c6),error("K has nonzero two-torsion"));
emb=nfroots(MS,subst(P6,x,t))[1];
up(w)=subst(lift(w),x,emb);
hbm=t^3+up(32-20*si)*t^2+up(-1512+216*si)*t+up(-2916+11664*si);
rr=nfroots(MS,hbm);
if(#rr!=1,error("unknown complementary cubic"));
root43v=up(d0*h0)/(rr[1]-up(theta43v));
if(root43v^3+up(d0*h1)*root43v^2+up(d0^2*h0*h2)*root43v+up(d0^3*h0^2),error("wrong 2-root"));
print("KUMMER ",[poldegree(P6),poldegree(P18),#rr]);
{
my(tally=0);
forprime(p=2,190000,my(pp=idealprimedec(FS,p));for(i=1,#pp,if(p^pp[i].f<=190000,tally++)));
if(tally!=17140,error("prime-ideal enumeration mismatch"));print("MINKCOUNT ",tally);
}
{
my(dspec=List());
for(j=1,5,my(p=S[j],baseprs=idealprimedec(KS,p),extprs=idealprimedec(MS,p));
  my(total=0);for(i=1,#baseprs,my(v=baseprs[i],uv=nfbasistoalg(KS,v[2]));
    if(idealval(KS,uv,v)!=1,error("base uniformizer"));
    my(above=select(w->idealval(MS,up(uv),w)>0,extprs));total+=#above;
    if(sum(k=1,#above,above[k].e*above[k].f)!=3*v.e*v.f,error("local degree"));
    for(k=1,#above,if(idealval(MS,nfbasistoalg(MS,above[k][2]),above[k])!=1,error("extension uniformizer")));
    my(d=#above-1+if(p==2,v.e*v.f,0));listput(dspec,[p,i,#above,d]));
  if(total!=#extprs,error("wrong contraction partition")));
print("LOCALDEGS ",Vec(dspec));
}
