read("field.gp");
match43=[[[1, 2], [3, 4], [5, 6]], [[1, 2], [3, 5], [4, 6]], [[1, 2], [3, 6], [4, 5]], [[1, 3], [2, 4], [5, 6]], [[1, 3], [2, 5], [4, 6]], [[1, 3], [2, 6], [4, 5]], [[1, 4], [2, 3], [5, 6]], [[1, 4], [2, 5], [3, 6]], [[1, 4], [2, 6], [3, 5]], [[1, 5], [2, 3], [4, 6]], [[1, 5], [2, 4], [3, 6]], [[1, 5], [2, 6], [3, 4]], [[1, 6], [2, 3], [4, 5]], [[1, 6], [2, 4], [3, 5]], [[1, 6], [2, 5], [3, 4]]];
pent43=[[1, 5, 9, 11, 13], [1, 6, 8, 10, 14], [2, 4, 8, 12, 13], [2, 6, 7, 11, 15], [3, 4, 9, 10, 15], [3, 5, 7, 12, 14]];
ovals43(rr)={my(mm=vector(15,j,sum(i=1,3,rr[match43[j][i][1]]*rr[match43[j][i][2]])),pt=vector(6,j,sum(i=1,5,mm[pent43[j][i]]^3)));return([mm,pt]);}

ov=ovals43(polroots(fi))[2];outerraw=round(real(prod(j=1,6,x-ov[j])));omap=lift(polredbest(outerraw,1)[2]);
ai=lift(subst(lift(raw[2]),x,rr[2]));ao=lift(subst(lift(raw[3]),x,rr[2]));zi=vector(36,j,lift(nfbasistoalg(nf,matid(36)[,j])));
{my(cnt=0);forprime(q=1009,300000,my(ri=polrootsmod(fi,q));if(#ri!=6,next);my(rp=polrootsmod(nf.pol,q));if(#rp!=36||!(nf.index%q),next);my(ro=polrootsmod(fo,q),ov=ovals43(ri)[2],oe=vector(6,j,subst(omap,x,ro[j])),link=vector(6,j,my(ix=select(z->oe[z]==ov[j],[1..6]));if(#ix!=1,error("outer link"));ro[ix[1]]),tab=vector(36));for(j=1,36,my(z=rp[j],u=subst(ai,x,z),v=subst(ao,x,z),i1=select(h->ri[h]==u,[1..6]),j1=select(h->link[h]==v,[1..6]));if(#i1!=1||#j1!=1,error("raw link"));tab[6*(i1[1]-1)+j1[1]]=vector(36,t,lift(subst(zi[t],x,z))));print([q,tab]);cnt++;if(cnt==5,break))}
