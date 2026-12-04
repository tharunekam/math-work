n3=nf2;polyNext=poly2;thetaNext=theta2;repsNext=reps2;dimNext=4;mvNext(v)=sum(i=1,#v,bittest(v[i],0)*2^(i-1));
sqQ(v,p)={if(!v,return(1));my(n=valuation(v,p),u=v/p^n);return(!(n%2)&&if(p==2,lift(Mod(u,8))==1,kronecker(lift(Mod(u,p)),p)==1))}
locds(p)={my(ps=idealprimedec(n3,p));return(vector(#ps,i,my(w=ps[i],u=nfbasistoalg(n3,w[2]),g=if(p==2,idealstar(n3,idealpow(n3,w,2*w[3]+1),1),nfmodprinit(n3,w)));[w,u,g]))}
locb(v,ds)={my(z=List());for(i=1,#ds,my(d=ds[i],w=d[1],vv=idealval(n3,v,w),a=v/d[2]^vv);listput(z,vv%2);if(w[1]==2,my(g=d[3],ll=ideallog(n3,a,g));for(k=1,#ll,if(!(g.cyc[k]%2),listput(z,ll[k]%2))),listput(z,!issquare(nfmodpr(n3,a,d[3])))));return(mvNext(Vec(z)))}
spanj(ss,z)=setunion(ss,Set(vector(#ss,i,bitxor(z,ss[i]))));
jacplace(p)={my(ds=locds(p),rat=if(p==2,[-1,2,5],[p,lift(znprimroot(p))]),sv=[0],classes=List(),sample=List(),dgs=vector(#ds,i,ds[i][1][3]*ds[i][1][4]));
 my(lins=sum(i=1,#dgs,dgs[i]==1),quads=sum(i=1,#dgs,dgs[i]==2),dim=valuation(1+lins*(lins-1)/2+quads,2)+if(p==2,2,0));
 for(i=1,#rat,sv=spanj(sv,locb(rat[i],ds)));
 my(nrat=#sv);
 for(h=1,5,for(xv=-60,60,my(xx=9*xv/h);if(sqQ(subst(polyNext,x,xx),p),my(b=locb(xx-thetaNext,ds));if(!setsearch(sv,b),sv=spanj(sv,b);listput(sample,[xx,b])))));
 my(locdim=valuation(#sv/nrat,2));
 for(i=1,16,if(setsearch(sv,locb(repsNext[i],ds)),listput(classes,i-1)));
 print("LOCAL ",[p,dgs,dim,locdim,Vec(sample),Vec(classes)]);
}
jacplace(3);

Gcontrol=vector(3,i,[-9,9,18][i]-theta2);
for(k=1,3,my(e=bnfisunit(nf2,Gcontrol[k],su2));if(!#e,error("control root not S-unit"));my(t=maskq2(Vec(e)%2),r=vector(5,j,maskq2(Vec(rm[,j]))),good=List());for(j=1,16,my(d=bitxor(t,maskq2(Vec(vecmask2(j-1)))));for(h=0,31,my(q=0);for(a=1,5,if(bittest(h,a-1),q=bitxor(q,r[a])));if(q==d,listput(good,j-1))));if(Vec(good)!=[[8,12,7][k]],error("control class mismatch"));print("RANK CONTROL ",[k,Vec(good)]));
if(poldisc(D2)%7==0,error("bad 7 reduction"));J7=subst(hyperellcharpoly(Mod(1,7)*D2),x,1);if(J7!=143,error("unexpected group order at seven"));print("CONTROL7 ",[J7]);
