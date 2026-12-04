enc2c(v)={my(z=lift(v),vv=vector(15,j,polcoef(z,j-1)),dd=denominator(vv));return([dd,dd*vv]);}
{
my(curves=List());
for(k=1,2,my(dat=qtwo[k],g=dat[3],q=dat[4],ec=dat[5],ct=List());
 for(j=1,#names2[k],my(t=names2[k][j],pt=ellcontrols2[k][j],ws=if(j==1,-q,nfroots(pairnf,x^2-subst(Vpair,x,9*t)/dat[2])[1]));
   if(j>1&&tocurve2(dat,9*t,ws)!=pt,error("signed ordinate mismatch"));
   listput(ct,[numerator(t),denominator(t),enc2c(ws),enc2c(pt[1]),enc2c(pt[2])]));
 listput(curves,[if(k==1,4,7),dat[1],enc2c(dat[2]),enc2c(q),vector(5,j,enc2c(polcoef(g,j-1))),[enc2c(ec.a2),enc2c(ec.a4),enc2c(ec.a6)],Vec(ct)]));
print("ALGEBRA ",[vector(16,j,polcoef(pairpoly,j-1)),vector(3,j,enc2c(polcoef(Qpair,j-1))),vector(5,j,enc2c(polcoef(Vpair,j-1))),Vec(curves)]);
}
