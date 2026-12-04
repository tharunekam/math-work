sumIDs(L)={my(a=L[1]);for(k=2,#L,a=idealadd(bf,a,L[k]));return(a);}
outS(I)={my(W=I);for(j=1,#Sps,my(v=idealval(bf,W,Sps[j]));if(v,W=idealdiv(bf,W,idealpow(bf,Sps[j],v))));return(idealhnf(bf,W));}
away(I,J)={my(H=I,D);while((D=idealadd(bf,H,J))!=one,H=idealdiv(bf,H,D));return(idealhnf(bf,H));}
polyAt(cc,X,Z)={my(d=#cc-1);return(sum(k=0,d,cc[k+1]*X^k*Z^(d-k)));}
localSquare(a,P)={if(P[1]==2,return(nfislocalpower(bf,P,a,2)));my(v=idealval(bf,a,P),pi=nfbasistoalg(bf,P[2]));return(!(v%2)&&issquare(nfmodpr(bf,a/pi^v,nfmodprinit(bf,P))));}
oddSymbol(a,b,P)={my(v=idealval(bf,a,P),w=idealval(bf,b,P),pi=nfbasistoalg(bf,P[2]),red=nfmodprinit(bf,P),u=nfmodpr(bf,a/pi^v,red),t=nfmodpr(bf,b/pi^w,red));
 return(if(issquare((-1)^(v*w)*u^w/t^v),1,-1));}
evalFisher(F,ms)={my(o=proveProduct(F,ms),t=F[1][8],g=o[4],a=o[3],q=o[2],cf=vector(5,i,polcoef(g,i-1,t)),qc=vector(3,i,polcoef(q,i-1,t)),d,X,Z,primes=[2,3,5,7,509],Ps=vector(5,j,idealprimedec(bf,primes[j])));
 one=matid(15);Sps=concat(Ps);
 if(outS(sumIDs(vector(5,i,idealhnf(bf,cf[i]))))!=one||outS(idealhnf(bf,poldisc(g,t)))!=one,error("insufficient good reduction"));
 d=denominator(nfalgtobasis(bf,a));a*=d^2;d=denominator(vector(3,i,nfalgtobasis(bf,qc[i])));qc*=d;
 my(I=outS(idealhnf(bf,a)),J=outS(sumIDs(vector(3,i,idealhnf(bf,qc[i])))),b=qc[3],delta=qc[2]^2-4*qc[1]*b);
 if(J!=one||idealadd(bf,I,idealhnf(bf,b))!=one||!delta||away(I,outS(idealhnf(bf,delta)))!=one,error("invalid rank-one good-place test"));
 my(N=idealnorm(bf,I),v=nfalgtobasis(bf,b),w=I^-1*v,r=v-I*floor(w),snd=matsnf(I));
 if(snd!=concat([N],vector(14,i,1))||r[2..15]!=vector(14,i,0)~||gcd(r[1],N)!=1||I[,1]!=N*nfalgtobasis(bf,1),error("quotient is not claimed cyclic ring"));
 print("CYCLIC EVIDENCE ",[N,r[1],kronecker(r[1],N),Vec(v),vector(15,i,Vec(I[i,]))]);
 my(good=kronecker(r[1],N),fin=1,rea=1,finite=List(),re=List(),wi=0);
 for(k=1,#Ps,for(j=1,#Ps[k],wi++;my(P=Ps[k][j],entry=witnesses[wi]);if(entry[1]!=primes[k]||entry[2]!=j,error("missing place"));
 X=nfbasistoalg(bf,Col(entry[3][1]));Z=nfbasistoalg(bf,Col(entry[3][2]));my(fv=polyAt(cf,X,Z),gv=polyAt(qc,X,Z));
 if(!fv||!gv||!localSquare(fv,P),error("incorrect local witness"));
 my(vv=nfhilbert(bf,a,gv,P));if(vv!=entry[3][3]||vv!=if(P[1]==2,checkDyadic(a,gv,P),oddSymbol(a,gv,P)),error("incorrect local sign"));fin*=vv;listput(finite,[P[1],j,vv])));
 if(wi!=#witnesses,error("duplicate or missing places"));
 for(j=1,bf.sign[1],my(fv=cf[1],gv=qc[1]);if(nfeltsign(bf,fv,j)<=0||!gv,error("real point"));my(vv=if(nfeltsign(bf,a,j)<0&&nfeltsign(bf,gv,j)<0,-1,1));rea*=vv;listput(re,[j,vv]));
 print("FISHER LOCAL ",[N,r[1],good,Vec(finite),fin,Vec(re),rea,good*fin*rea]);}
