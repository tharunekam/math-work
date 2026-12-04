read("../field.gp");F=nf;
read("../../../general/ratio2/classes.gp");read("../../../general/ratio2/pair.gp");read("../../../general/ratio2/shared45.gp");
Mm=nfinit(p45);if(abs(Mm.disc)!=disc45,error("incorrect marked-matching field"));
u=varhigher("orbit36",x);ff=nffactor(Mm,subst(F.pol,x,u));deg=vector(matsize(ff)[1],i,poldegree(ff[i,1]));
if(deg!=[4,8,8,16]||prod(i=1,4,ff[i,1])!=subst(F.pol,x,u),error("relative decomposition"));
H=ff[4,1];
fi=x^6+10*x^4-10*x^3+4*x+10;
I36=matid(36);I45=matid(45);
vfile="../projected-units/principals.jsonl";pcs=readvec(vfile);N=#pcs;Ac=matconcat(vector(N,j,Col(pcs[j][1])));
BF=vector(36,j,lift(nfbasistoalg(F,I36[,j])));BM=vector(45,j,lift(nfbasistoalg(Mm,I45[,j])));
Hx=matconcat(vector(17,j,nfalgtobasis(Mm,polcoef(H,j-1))));if(denominator(Hx)!=1,error("nonintegral orbit factor"));
rb(n,a)={my(f=charpoly(nfbasistoalg(n,a)),d=poldegree(f),c=vector(d,k,abs(polcoef(f,d-k))),q=1);while(sum(k=1,d,c[k]*q^(d-k))>=q^d,q*=2);return(q);}
frb=vector(36,j,rb(F,I36[,j]));mrb=vector(45,j,rb(Mm,I45[,j]));mx=vecmax(vector(N,j,sum(k=1,36,abs(Ac[k,j])*frb[k])));
tm=matrix(45,45,i,j,nfelttrace(Mm,nfeltmul(Mm,I45[,i],I45[,j])));iv=tm^-1;dualmax=ceil(vecmax(vector(45,j,sum(i=1,45,abs(iv[i,j])*mrb[i]))));cbound=45*dualmax*mx^16; print("BOUND ",[mx,dualmax,cbound]);
zz=matrix(45,N);modprod=1;extra=0;Lq=List();
pushq(q)={my(roots=polrootsmod(F.pol,q),ert=polrootsmod(Mm.pol,q));if(#roots!=36||#ert!=45,error("nonsplit"));my(ef=matrix(36,36,i,j,subst(BF[j],x,roots[i])),em=matrix(45,45,i,j,subst(BM[j],x,ert[i])),hr=em*Hx,values=ef*Ac,glob=matrix(45,N));if(denominator(ef)!=1||denominator(em)!=1,error("denom"));
 for(i=1,45,my(h=Polrev(Vec(hr[i,]),u),sel=select(j->!subst(h,u,roots[j]),[1..36]));if(#sel!=16,error("orbit"));glob[i,]=vector(N,k,prod(j=1,16,values[sel[j],k])));
 my(rec=em^-1*glob);
 if(modprod>2*cbound,if(Mod(1,q)*zz!=rec,error("extra split residue"));extra++;print("CONTROL ",q);return());
 zz+=modprod*lift((rec-zz)/Mod(modprod,q));modprod*=q;
 if(modprod>2*cbound,zz=matrix(45,N,i,j,my(h=zz[i,j]);if(2*h>modprod,h-modprod,h));if(vecmax(vector(N,j,vecmax(abs(zz[,j]))))>cbound,error("coordinate bound")));
 listput(Lq,q);print("CRT ",[q,#Str(modprod)]);
}
forprime(q=10^8,10^8+2*10^6,if(F.index%q && Mm.index%q && #polrootsmod(fi,q)==6,pushq(q);if(extra>=2,break)));
if(extra!=2||modprod<=2*cbound,error("insufficient CRT"));
for(j=1,N,if(nfeltnorm(Mm,zz[,j])!=pcs[j][2]^20,error("absolute determinant norm")));print("ALL ABSOLUTE NORMS ",N);
for(j=1,N,print("IMAGE ",Vec(zz[,j])));
