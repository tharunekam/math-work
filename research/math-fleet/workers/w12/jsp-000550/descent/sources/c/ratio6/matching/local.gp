\\ Reconstruct the short two-torsion root from the four roots in the complementary pairs.
upM(z)=rnfeltup(rrnf,z);
rawRoot6=rnfeltreltoabs(rrnf,Mod(x,rr6));
ssM=-upM(polcoef(v6,3));ppM=upM(polcoef(v6,2))-rawRoot6;
dlM=(-2*upM(polcoef(v6,1))-ssM*rawRoot6)/(4*ppM-ssM^2);clM=(rawRoot6-dlM*ssM)/2;
tpu=varhigher("paSum",x);pu=Mod(tpu,tpu^2-ssM*tpu+ppM);
tpr=varhigher("paRoot",tpu);pRoot=Mod(tpr,tpr^2-pu*tpr+clM+dlM*pu);
orRoot=subst(lift(thetaNext),x,pRoot);
rShort=-upM(polcoef(dat6[1][3],4))*trace(norm(969/(orRoot-1)-s0List[1]))+upM(Ebas.a2/3);
if(rShort^3-upM(Ebas.c4)*rShort/48-upM(Ebas.c6)/864,error("wrong short torsion root"));
older=vector(#tagAll,i,upM(polcoef(tagAll[i],0))+rShort*upM(polcoef(tagAll[i],1)));
condVal(w)={my(p=w[1],U=if(p==2,idealstar(nr45,idealpow(nr45,w,2*w[3]+1),1,2),nfmodprinit(nr45,w)));return([w,U]);}
\\ Only even invariant factors of the dyadic unit group contribute a squareclass bit.
vecAt6(z,D)=concat(vector(#D,i,my(w=D[i][1],un,v=nfeltval(nr45,z,w,&un));if(v==+oo,error("zero Kummer component"));if(w[1]==2,my(c=Vec(ideallog(nr45,un,D[i][2])),js=select(j->D[i][2].cyc[j]%2==0,[1..#c]));concat([v%2],vector(#js,j,c[js[j]]%2)),[v%2,!issquare(nfmodpr(nr45,un,D[i][2]))])));
localBasis6(zb,D)={
 my(p=D[1][1][1],den=denominator(zb),vp=valuation(den,p),h=vp%2,a=(den*zb)*p^h,d=den/p^vp);
 for(iN=3,13,my(N=2^iN,m=p^N,df=lift(1/Mod(d,m)),z=(a*df)%m);
 if(z==vector(45,i,0)~,next);
 if(vecmin(vector(#D,i,my(w=D[i][1],v=nfeltval(nr45,z,w));N*w[3]-v-if(p==2,2*w[3],0)))>0,return(vecAt6(z,D))));
 error("local squareclass truncation failed");
}
VBB6=vector(#VV6,k,nfalgtobasis(nr45,VV6[k]));oldBB6=vector(#older,k,nfalgtobasis(nr45,older[k]));
spanAdd6(M,v)={my(A=matconcat([M;Mat(v)]));if(matrank(Mod(A,2))>matsize(M)[1],return(A));return(M);}
testX6(z,M,r,E,ctx,D)={my(d=4*z^3+E.b2*z^2+2*E.b4*z+E.b6);if(type(d)=="t_COL",d=nfbasistoalg(pairnf,d));if(!d||!sqB(d,ctx),return(M));return(spanAdd6(M,vecAt6(upM(z)-r,D)));}
loc6(p,ii)={
 my(ps=idealprimedec(pairnf,p),P=ps[ii],ctx=ctxB(P),ws=rnfidealprimedec(rrnf,P),D=vector(#ws,i,condVal(ws[i])),grp=vector(#VV6,k,localBasis6(VBB6[k],D)),old=vector(#older,k,localBasis6(oldBB6[k],D)),dim=#grp[1],tar=#ws-1+if(p==2,P[3]*P[4],0),uni=nfbasistoalg(pairnf,P[2]),wits=List(),stored);
 for(jj=1,2,my(j=if(jj==1,1,3),ee=dat6[j][5],ch=elllocalred(ee,P)[3],pre=ellchangecurve(ee,ch),theta=(upM(sc6[j])*rShort-upM(ee.a2/3+ch[2]))/upM(ch[1])^2,m=matrix(0,dim),idx=if(j==1,[1,2],[1,3,4]));
 if(j==3&&sqB(sc6[3],ctx),print("LOCAL ",[p,ii,j,tar,dim,vector(#grp,i,row6(grp[i])),vector(#old,i,row6(old[i])),vector(matsize(stored)[1],i,row6(Vec(stored[i,])))]);listput(wits,[j,0]);next);
 for(i=1,#idx,m=spanAdd6(m,old[idx[i]]));m=spanAdd6(m,(old[5]+old[6]+old[9])%2);
 if(p==2&&matsize(m)[1]<tar,my(fv=varhigher("fLo",tpr),fx=truncate(ellformalpoint(pre,2*P[3]+8,fv)[1]*fv^2));for(h=1,2*P[3]+2,for(k=1,if(P[4]==1,1,15),my(tau=uni^h*if(k==1,1,nfbasistoalg(pairnf,matid(15)[,k])));if(idealval(pairnf,tau,P)!=h,next);my(z=subst(fx,fv,tau)/tau^2,N=testX6(z,m,theta,pre,ctx,D));if(matsize(N)[1]>matsize(m)[1],m=N;listput(wits,[j,1,h,k]));if(matsize(m)[1]==tar,break(2)))));
 if(matsize(m)[1]<tar,for(k=1,350,my(z=if(k<=45,k-1,if(k<=90,(k-46)*uni,if(k<=135,ellchangepoint(seeds6[j][1],ch)[1]+(k-91)*uni,nfbasistoalg(pairnf,vector(15,l,random(7)-3)~)*uni^(random(7)-2)))),N=testX6(z,m,theta,pre,ctx,D));if(matsize(N)[1]>matsize(m)[1],m=N;listput(wits,[j,2,k]));if(matsize(m)[1]==tar,break)));
 if(matsize(m)[1]>tar,error("local Kummer dimension"));if(j==1,stored=m);
 print("LOCAL ",[p,ii,j,tar,dim,vector(#grp,i,row6(grp[i])),vector(#old,i,row6(old[i])),vector(matsize(m)[1],i,row6(Vec(m[i,])))]));print("WIT ",[p,ii,Vec(wits)]);
}
setrand(12042026);
if(type(neededPrimes)!="t_VEC",neededPrimes=[3,5,7,71,2141,2]);
for(k=1,#neededPrimes,my(p=neededPrimes[k],ps=idealprimedec(pairnf,p));for(j=1,#ps,loc6(p,j)));
