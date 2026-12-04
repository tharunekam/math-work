pC=4679;rootsC=polrootspadic(pairpoly,pC,14);
if(#rootsC!=15,error("not completely split"));
embedC(v,root)=subst(lift(v),y,root)+O(pC^14);
reduceC(z)={if(padicprec(z,pC)<1,error("insufficient precision"));return(lift(Mod(z,pC)))};
lgC(ec,P,n)={my(R=ellmul(ec,P,n));if(#R==1,return(0));my(z=-R[1]/R[2]);if(valuation(z,pC)<1,error("invalid formal point"));return(reduceC(z/(pC*n)));};
matrices2=vector(2);
{
for(k=1,2,my(e0=qtwo[k][5],M=matrix(15,#ellcontrols2[k]));
 for(i=1,15,my(root=rootsC[i],aa=vector(5,j,embedC(e0[j],root)),ee=ellinit(aa,pC+O(pC^14)),ef=ellinit(vector(5,j,reduceC(aa[j])),pC),n=ellcard(ef));
   if(valuation(ee.disc,pC)||n%pC==0,error("bad prime or anomalous order"));
   for(j=1,#ellcontrols2[k],my(pt=ellcontrols2[k][j]);M[i,j]=lgC(ee,vector(2,h,embedC(pt[h],root)),n));
   print("LOG ",[if(k==1,4,7),reduceC(root),n,Vec(M[i,])]));
 matrices2[k]=M;
 print("RANK ",[if(k==1,4,7),Vec(names2[k]),matrank(Mod(M,pC)),lift(matker(Mod(M,pC)))]));
}
