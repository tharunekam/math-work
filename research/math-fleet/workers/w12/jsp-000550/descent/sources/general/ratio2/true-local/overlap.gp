Mnf=nfinit(p45);if(abs(Mnf.disc)!=disc45,error("incorrect maximal order"));
root7=-(bigroot45+to45(18*polcoef(Vpair,3)+2*18^2))/to45(qtwo[2][2]);
H=ellsub(qtwo[2][5],hs43[2][1],hs43[2][4]);P=ellsub(qtwo[2][5],hs43[2][1],ellcontrols2[2][4]);
if(ellmul(qtwo[2][5],H,2)!=P||invcurve2(qtwo[2],P)!=72/7,error("global overlap map"));
ee7=vector(5,k,to45(qtwo[2][5][k]));q7=to45(qtwo[2][4]);g7=vector(5,k,to45(polcoef(qtwo[2][3],k-1)));hx7=to45(H[1]);hy7=to45(H[2]);
u7=prod(k=1,24,if(bittest(13975888,k-1),Vkn[k],1));
{
my(total=0,iq=0,it=0,iqtors=0,ibs=0,ip=0,npr=0);
forprime(p=7,199,npr++;my(ws=idealprimedec(Mnf,p));
 for(j=1,#ws,my(w=ws[j]);if(w[4]>1&&p^w[4]>4200,next);my(md=nfmodprinit(Mnf,w),ec=qtwo[2][5],ee=ellinit(vector(5,k,nfmodpr(Mnf,ee7[k],md))));
  my(q=nfmodpr(Mnf,q7,md),g=vector(5,k,nfmodpr(Mnf,g7[k],md)));
  my(xg=hx7,Qx,rx=nfmodpr(Mnf,root7,md),vv);
  if(idealval(Mnf,xg,w)<0,Qx=[0];iq++;vv=1+0*rx,
   Qx=[nfmodpr(Mnf,xg,md),nfmodpr(Mnf,hy7,md)];if(Qx[1]==rx,iqtors++;vv=3*rx^2+2*ee.a2*rx+ee.a4,vv=Qx[1]-rx));
  if(!ellisoncurve(ee,Qx),error("bad overlap half reduction"));
  if(!vv||issquare(nfmodpr(Mnf,u7,md))!=issquare(vv),error("wrong marked Kummer mask ",[p,j]));
  my(Px=elladd(ee,Qx,Qx),poss=List(),z,ww,xx,yy);
  if(p==7,it++;if(!issquare(g[5],&ww),error("no overlap at infinity"));
   forstep(sg=-1,1,2,listput(poss,[2*q*sg*ww,q*g[4]+g[2]*sg*ww])),
   z=nfmodpr(Mnf,72/7-18,md);if(!issquare(sum(k=1,5,g[k]*z^(k-1)),&ww),error("no overlap ordinate"));
   forstep(sg=-1,1,2,my(s=sg*ww);if(!z,ibs++;if(s==q,listput(poss,[0]),xx=g[2]^2/(4*q^2)-g[3];listput(poss,[xx,(-g[2]*xx-2*q^2*g[4])/(2*q)])),
    xx=(2*q*(s+q)+g[2]*z)/z^2;yy=((xx^2-4*q^2*g[5])*z-g[2]*xx-2*q^2*g[4])/(2*q);listput(poss,[xx,yy]))));
  if(!sum(k=1,#poss,poss[k]==Px),error("overlap quartic fiber mismatch ",[p,j]));
  if(#Px==1,ip++);total++);print("CHECKED PRIME ",[p,total]));
print("OVERLAP EVERY MARKED PRIME ",[npr,total,it,iq,iqtors,ibs,ip]);
}
