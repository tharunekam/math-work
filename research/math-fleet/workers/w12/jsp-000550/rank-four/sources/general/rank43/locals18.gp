\\ Computes exact, not statistical, local restrictions whenever sampled image reaches its known dimension.
mne43=ellminimalmodel(E43,&ur43);
if(#mne43<10,error("expected a global minimal model"));
thetaMin=(roote-up43(ur43[2]))/up43(ur43[1])^2;
knownMin=ellchangepoint(p43,ur43);
if(!prod(i=1,#knownMin,ellisoncurve(mne43,knownMin[i])),error("point transformation"));
localrows43=normrows43;
mkdata43(pr)={my(p=pr.p,un=nfbasistoalg(m18,pr[2]),md=if(p==2,idealstar(m18,idealpow(m18,pr,2*pr[3]+1),1,2),nfmodprinit(m18,pr)));return([pr,un,md]);}
localbits43(v,d)={my(pr=d[1],z=idealval(m18,v,pr),unit=v/d[2]^z,rr);if(pr.p==2,rr=Vec(ideallog(m18,unit,d[3]))%2,rr=[!issquare(nfmodpr(m18,unit,d[3]))]);return(concat([z%2],rr));}
bits43(v,ds)=concat(vector(#ds,j,localbits43(v,ds[j])));
tryx43(xv,pr,ds,prows)={
  my(rhs=4*xv^3+mne43.b2*xv^2+2*mne43.b4*xv+mne43.b6,bs);
  if(!rhs,return(prows));
  if(pr.p==2,if(!nfislocalpower(bn,pr,rhs,2),return(prows)),my(vv=idealval(bn,rhs,pr),un=nfbasistoalg(bn,pr[2]));if(vv%2 || !issquare(nfmodpr(bn,rhs/un^vv,nfmodprinit(bn,pr))),return(prows)));
  bs=bits43(up43(xv)-thetaMin,ds);
  if(matrank(Mod(matconcat([prows;Mat(bs)]),2))>matsize(prows)[1],listput(locw43,lift(xv));return(matconcat([prows;Mat(bs)])));
  return(prows)
}
oneplace43(pr6,p,plnum)={
  my(ps=above43(idealprimedec(m18,p),pr6),ds=vector(#ps,i,mkdata43(ps[i])),target=#ps-1+if(p==2,pr6.e*pr6.f,0));
  my(bmat=Mat(vector(#gen18,i,Col(bits43(gen18[i],ds)))),sz=matsize(bmat)[1],prows=matrix(0,sz),xx,un=nfbasistoalg(bn,pr6[2]),shift0,rr,mm,kk,lam);
  locw43=List();for(i=1,#knownMin,my(bs=bits43(up43(knownMin[i][1])-thetaMin,ds),aug=matconcat([prows;Mat(bs)]));if(matrank(Mod(aug,2))>matsize(prows)[1],prows=aug;listput(locw43,lift(knownMin[i][1]))));
  if(matsize(prows)[1]<target,
    for(steps=1,600,my(sc=random(10)-3,rsmall=sqrtint(p),xv=nfbasistoalg(bn,vector(6,i,random(2*rsmall+5)-rsmall-2)~)*un^sc);
      if(steps%3==0,xv+=knownMin[1+random(2)][1]);
      prows=tryx43(xv,pr6,ds,prows);if(matsize(prows)[1]==target,break)));
  if(matsize(prows)[1]>target,error("local Kummer image too big"));
  if(matsize(prows)[1]<target,print("INCOMPLETE ",[p,plnum,#ps,target,matsize(prows)[1]]);return());
  kk=lift(matker(Mod(prows,2)))~;
  if(matsize(kk)[1],
    mm=(kk*bmat)%2;
    for(i=1,matsize(mm)[1],my(aug=matconcat([localrows43;Mat(Vec(mm[i,]))]));if(matrank(Mod(aug,2))>matsize(localrows43)[1],localrows43=aug;print("new local constraint ",[p,plnum]," mask ",println43(Vec(mm[i,]),2)))));
  print("WITNESSES ",[p,plnum,Vec(locw43)]);print("LOCAL exact ",[p,plnum,#ps,target,sz,42-matsize(localrows43)[1]]);
}
setrand(4317);
for(jj=1,5,my(pp=[7,181,5,3,2][jj],prL=idealprimedec(bn,pp));for(k=1,#prL,oneplace43(prL[k],pp,k)));
print("Selmer ambient dimension ",42-matsize(localrows43)[1]);print("kernel ",lift(matker(Mod(localrows43,2))));
