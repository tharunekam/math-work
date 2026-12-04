Mnf=nfinit(p45);Kroot=vector(2,i,my(dat=qtwo[i],t0=dat[1]);-(bigroot45+to45(t0*polcoef(Vpair,3)+2*t0^2))/to45(dat[2]));
ctrlR=vector(2,i,my(h=Vec(hs43[i]),ee=qtwo[i][5]);vector(#h,k,if(k==1,h[k],if(i==1&&k==3||i==2&&(k==3||k==4),ellsub(ee,h[1],h[k]),h[k]))));
targets=concat(vector(2,i,vector(#ctrlR[i],j,to45(ctrlR[i][j][1])-Kroot[i])));
mx=matrix(0,24);myrows=List();
{
forprime(q=7,1500,if(q!=509,
 my(ps=select(pr->pr[4]==1,idealprimedec(Mnf,q)));
 for(k=1,#ps,my(w=ps[k],md=nfmodprinit(Mnf,w),v=vector(24,j,!issquare(nfmodpr(Mnf,Vkn[j],md))),aug=matconcat([mx;Mat(v)]));
 if(matrank(Mod(aug,2))<=matsize(mx)[1],next);
 my(tt=vector(#targets,j,my(s=idealval(Mnf,targets[j],w));if(s%2,error("odd valuation"));!issquare(nfmodpr(Mnf,targets[j]/q^s,md))));
 listput(myrows,tt);mx=aug));
 if(matsize(mx)[1]==24,break));
}
if(matsize(mx)[1]!=24,error("Kummer matrix rank"));
sol=lift(Mod(mx,2)^-1*Mod(Mat(Vec(myrows)~),2));
print("CONTROLS OR ANCHOR ",vector(#targets,j,rowmask(sol[,j])));
