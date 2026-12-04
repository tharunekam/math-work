Mnf=nfinit(p45);if(abs(Mnf.disc)!=disc45,error("bad maximal order"));
Kroot=vector(2,i,my(dat=qtwo[i],t0=dat[1]);-(bigroot45+to45(t0*polcoef(Vpair,3)+2*t0^2))/to45(dat[2]));
{
my(ks=vecsort(real(nfeltembed(pairnf,Mod(y,pairpoly)))[1..3]),midx=[1..9]);
my(cuts=vector(2,i,round((ks[i]+ks[i+1])*2^29)/2^30));
my(sigs=vector(2,i,nfeltsign(Mnf,Femb45-cuts[i])));
my(gr=vector(3,i,select(j->1+(sigs[1][j]>0)+(sigs[2][j]>0)==i,midx)));
if(vector(3,i,#gr[i])!=[3,3,3],error("real decomposition"));
for(ii=1,2,my(th=Kroot[ii],em=real(nfeltembed(Mnf,th))[1..9],ids=List());
 for(i=1,3,my(zz=vecsort(vector(3,j,em[gr[i][j]])),sep=round((zz[1]+zz[2])*2^79)/2^80);
 my(ss=nfeltsign(Mnf,th-sep),good=select(j->ss[j]<0,gr[i]));if(#good!=1,error("minimum not unique"));my(cols=vector(24,j,nfeltsign(Mnf,Vkn[j])[good[1]]<0));print("REAL CONSTRAINT ",[ii,i,good[1],rowmask(cols)])));
}
