cubeSqrt6(d)={my(n0=nfbasistoalg(pairnf,1),ns=norm(d),n);if(!nfeltissquare(pairnf,ns,&n),error("cubic norm not square"));n=nfbasistoalg(pairnf,n);if(poldegree(lift(d),x)<1,my(z);if(!nfeltissquare(pairnf,lift(d),&z),error("not a square scalar"));return(nfbasistoalg(pairnf,z)));my(tr=trace(d),e2=(tr^2-trace(d^2))/2,ff=(x^2-tr)^2-8*n*x-4*e2,roots=nfroots(pairnf,ff));for(i=1,#roots,my(T=roots[i],S=(T^2-tr)/2,z=(T*d+n)/(d+S));if(z^2==d,return(z)));error("no cubic square root");}
RR=ellmul(E40,Hpts6[2],2);vv0=RR[2];uu0=RR[1];
g0raw=(bd^4-2*(a40+3*uu0)*bd^2-8*vv0*bd+(a40+uu0)^2-4*(d40+a40*uu0+uu0^2))/chH;
ij0=invq(g0raw);m0=ij0[2]*std[1]/(ij0[1]*std[2]);g0=g0raw/m0;if(invq(g0)!=std||!nfeltissquare(pairnf,m0)||!nfeltissquare(pairnf,polcoef(g0,4,bd)/chH),error("zero class model"));
hh0=zhg(g0);z0=cubeSqrt6(hh0[1]);if(z0^2!=hh0[1],error("wrong zeroclass square root"));
M0=h1[1]*z0;if(M0^2!=hh0[1]*h1[1]^2,error("Fisher triple square"));expr=hh0[1]*h1[1]*h1[2]/M0;
ga=Polrev(vector(3,k,polcoef(lift(polcoef(expr,k-1,bd)),2,x)/(9*sc^2)),bd);
if(!ga,error("gamma zero"));ga/=polcoef(ga,poldegree(ga,bd),bd);
print("VERIFIED CUBIC SQUARE ROOT AND GAMMA ",poldegree(ga,bd));
valueGa(u,w)=sum(i=0,2,polcoef(ga,i,bd)*u^i*w^(2-i));
axs=[[1,0],[0,1],[-vv[1],-vv[2]]];IG=idealhnf(pairnf,0);
{for(i=1,3,my(Pi=axs[i]);IG=idealadd(pairnf,IG,valueGa(Pi[1],Pi[2]));for(j=1,i-1,my(Pj=axs[j],a=valueGa(Pi[1]+Pj[1],Pi[2]+Pj[2])-valueGa(Pi[1],Pi[2])-valueGa(Pj[1],Pj[2]));IG=idealadd(pairnf,IG,a)));}
print("NINE-GENERATOR CONTENT IDEAL READY");
bnCt=bnfinit(pairnf,1);pr23=idealprimedec(pairnf,23)[1];cbit=-1;
{for(k=0,1,my(J=idealdiv(pairnf,IG,idealpow(pairnf,pr23,k)),q=bnfisprincipal(bnCt,J,3),e=nfbasistoalg(pairnf,q[2]));if(idealhnf(pairnf,e)!=J,next);cbit=k;break);}
if(cbit<0,error("no content class certificate"));
chiI=if(cbit&&!sqTest(chH,pr23,nfmodprinit(pairnf,pr23)),-1,1);
locCT=List();pp=idealprimedec(pairnf,47);
{for(j=1,#localRows,my(row=localRows[j],P=pp[row[2]],md=nfmodprinit(pairnf,P),u=-vv[1],w,ok=0);for(k=0,8,w=row[4]+47*k-vv[2];if(valueGa(u,w)&&sqTest(eval1(u,w),P,md),ok=1;break));if(!ok,error("exceptional lift"));listput(locCT,[row[2],nfeltval(pairnf,valueGa(u,w),P),idealval(pairnf,IG,P)]));}
ans=chiI*prod(i=1,#locCT,(-1)^(locCT[i][2]-locCT[i][3]));print("CONTROL CONTENT AND LOCAL CORRECTIONS ",[cbit,chiI,Vec(locCT),ans]);if(ans!=1,error("wrong known-zero pairing"));
jTest=idealdiv(pairnf,pp[2],pr23);gg=bnfisprincipal(bnCt,jTest,3);gTest=nfbasistoalg(pairnf,gg[2]);
if(idealhnf(pairnf,gTest)!=jTest||sqTest(chH,pr23,nfmodprinit(pairnf,pr23)),error("inert class test"));
print("INERT IDEAL CLASS HNF TEST ",[pr23[1],pp[2][1],pp[2][4],-1]);
