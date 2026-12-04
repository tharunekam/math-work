verifychart(p,ii,rt,d)={
 my(g=rt[1],q=Mod(rt[2],p),E=ellinit([0,rt[3][1],0,rt[3][2],rt[3][3]],p),roots=rt[4],m=Map(),A=vector(2^#roots,k,List()),t0=Mod(if(ii==1,-18,18),p));
 my(aa=Mod(g[5],p),b=Mod(g[4],p),c=Mod(g[3],p),dd=Mod(g[2],p));
 for(k=1,#d,my(t=d[k]);if(t==p,my(w);if(issquare(aa,&w),forstep(sg=-1,1,2,my(pt=[2*q*sg*w,q*b+dd*sg*w]);if(!ellisoncurve(E,pt),error("infinite point"));mapput(m,pt,t))),
  my(z=9*t-t0,v=sum(j=1,5,g[j]*z^(j-1)),w);if(issquare(v,&w),
   forstep(sg=-1,1,2,my(x0,y0,pt);if(!z,
     if(sg*w==q,pt=[0],x0=dd^2/(4*q^2)-c;pt=[x0,(-dd*x0-2*q^2*b)/(2*q)]),
     x0=(2*q*(sg*w+q)+dd*z)/z^2;y0=((x0^2-4*q^2*aa)*z-dd*x0-2*q^2*b)/(2*q);pt=[x0,y0]);
   if(!ellisoncurve(E,pt),error("finite chart"));mapput(m,pt,t)))));
 my(t,nt=1);if(mapisdefined(m,[0],&t),listput(A[1],t));
 for(k=0,p-1,my(x0=Mod(k,p),v=x0^3+E.a2*x0^2+E.a4*x0+E.a6,y0);
  if(issquare(v,&y0),my(mask=0);
   for(j=1,#roots,my(r=Mod(roots[j][1],p),s=if(x0==r,3*r^2+2*E.a2*r+E.a4,x0-r));if(!s,error("bad torsion"));mask+=2^(j-1)*(!issquare(s)));
   forstep(sg=-1,1,2,if(!y0&&sg==1,next);nt++;my(Q=[x0,sg*y0],P=elladd(E,Q,Q));
   if(mapisdefined(m,P,&t),listput(A[mask+1],t)))));
 if(nt!=ellcard(E),error("incomplete finite group"));
 return([vector(#roots,j,roots[j][2]),vector(#A,j,Set(A[j]))])
}
par(mask,r)=hammingweight(bitand(mask,r))%2;
{
my(L=vector(2,i,Set(vector(2^#vrbases[i],j,my(m=0);for(k=1,#vrbases[i],if(bittest(j-1,k-1),m=bitxor(m,vrbases[i][k])));m))));
for(z=1,#vrdata,my(r=vrdata[z],p=r[1],i=r[2],ds=select(t->t==p||sum(x=0,p-1,((t^5-2)*x^4-5*(t^3-2)*x^2+4*(t-2))%p==0),r[3]));
 my(tabs=vector(#r[4],k,verifychart(p,i,r[4][k],ds)),keep=List());
 for(h=1,#L[i],my(mask=L[i][h],s=ds);
  for(k=1,#tabs,my(tab=tabs[k],bits=sum(j=1,#tab[1],2^(j-1)*par(mask,tab[1][j])));s=setintersect(s,tab[2][bits+1]));
  for(k=1,#r[5],my(tab=r[5][k]);s=setintersect(s,tab[2+par(mask,tab[1])]));if(#s,listput(keep,mask)));
 if(#keep<#L[i],print("CUT ",[p,i,#L[i],#keep]));L[i]=Vec(keep));
print("FINAL ",L);
}
