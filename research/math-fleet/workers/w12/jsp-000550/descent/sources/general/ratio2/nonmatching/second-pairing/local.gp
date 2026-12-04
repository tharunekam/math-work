translatedLocal(dat,vv,repar)={my(cf=dat[1],a2=dat[2],qc=dat[3],t=CTt,Ps=vector(5,i,idealprimedec(bf,[2,3,5,7,509][i])));one=matid(15);Sps=concat(Ps);
 if(outS(sumIDs(vector(5,i,idealhnf(bf,cf[i]))))!=one||outS(idealhnf(bf,poldisc(Polrev(cf,t),t)))!=one||outS(idealhnf(bf,bf.disc))!=one,error("insufficient good set"));
 my(Ic=sumIDs(vector(3,i,idealhnf(bf,qc[i]))),g=nfbasistoalg(bf,bnfisprincipal(bf,Ic,3)[2]));if(idealhnf(bf,g)!=Ic,error("content generator"));qc/=g;if(sumIDs(vector(3,i,idealhnf(bf,qc[i])))!=one,error("primitive gamma"));
 my(ids=idealnumden(bf,a2),Iall=outS(idealmul(bf,ids[1],ids[2])),disc=qc[2]^2-4*qc[1]*qc[3],Iq=away(Iall,idealhnf(bf,disc)),J=idealdiv(bf,Iall,Iq),ss=matsnf(Iq),v=nfalgtobasis(bf,qc[3]),N=idealnorm(bf,J),w=v-J*floor(J^-1*v),r=w[1]);
 if(!disc||idealadd(bf,Iq,J)!=one||!prod(i=1,15,issquare(ss[i]))||idealadd(bf,J,qc[3])!=one||away(J,idealhnf(bf,disc))!=one,error("good-place split/support"));
 if(matsnf(J)!=concat([N],vector(14,i,1))||J[,1]!=N*nfalgtobasis(bf,1)||w[2..15]!=vector(14,i,0)~||gcd(r,N)!=1,error("ring not cyclic"));
 print("IDEAL ",[ss,N,r,kronecker(r,N)]);my(fin=1,rea=1,ind=0,L=List(),rs=List());
 for(i=1,#Ps,for(j=1,#Ps[i],my(P=Ps[i][j],ch=1,e,available=(ind<#vv&&vv[ind+1][1]==P[1]&&vv[ind+1][2]==j));
  if(P[1]==2&&!localSquare(a2,P),error("dyadic argument is not square"));
  if(available,ind++;e=vv[ind];my(X=nfbasistoalg(bf,Col(e[3])),Z=nfbasistoalg(bf,Col(e[4])),f=polyAt(cf,X,Z),b=polyAt(qc,X,Z));
   if(!f||!b||!localSquare(f,P),error("invalid projective local parameter"));ch=nfhilbert(bf,a2,b,P);if(ch!=if(P[1]==2,1,oddSymbol(a2,b,P)),error("incorrect Hilbert symbol")),if(P[1]!=2,error("missing odd witness")));
  fin*=ch;listput(L,[P[1],j,ch,available])));
 if(ind!=#vv||#repar!=bf.sign[1],error("point list mismatch"));
 for(j=1,bf.sign[1],my(xr=repar[j][1]/repar[j][2],fr=polyAt(cf,xr,1),br=polyAt(qc,xr,1));if(nfeltsign(bf,fr,j)<=0||!br,error("real point"));
  my(ch=if(nfeltsign(bf,a2,j)<0&&nfeltsign(bf,br,j)<0,-1,1));rea*=ch;listput(rs,ch));
 print("SIGNS ",[Vec(L),fin,Vec(rs),rea,fin*rea*kronecker(r,N)]);}
