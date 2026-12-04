\\ Supplemental independent checker. Read after the frozen type-method/verify.gp.
ctReviewEll(z)=polcoef(lift(z),2,x)/(9*sc^2);
ctReviewH(t,w)=sum(j=0,2,polcoef(h1[2],j,bd)*t^j*w^(2-j));
ctReviewValues(t,w)=vector(3,i,ctReviewEll(h2[1]*UC[i]*ctReviewH(t,w)))~;
ctReviewQuartic(t,w)=sum(j=0,4,polcoef(g304,j,bd)*t^j*w^(4-j));
ctReviewQ=matrix(3,3,i,j,ctReviewEll(h1[1]*h2[1]*UC[i]*UC[j]));
ctReviewDet=matdet(ctReviewQ);ctReviewAdj=ctReviewDet*ctReviewQ^-1;
{for(i=0,5,my(t=if(i==5,1,i),w=if(i==5,0,1),h=ctReviewValues(t,w),d=-h~*ctReviewAdj*h);if(d!=-ctReviewDet*16*polcoef(gH,4,bd)*ctReviewQuartic(t,w)/9,error("dual quartic mismatch")))}
print("SUPPLEMENT independent dual conic discriminant identity at five interpolation inputs and infinity");
ctReviewAxes=[[1,0],[0,1],[-vv[1],-vv[2]]];ctReviewI=idealhnf(pairnf,0);ctReviewN=0;
{for(a=1,2,for(b=a+1,3,my(e=ctReviewAxes[a],f=ctReviewAxes[b],q0=ctReviewValues(e[1],e[2]),q2=ctReviewValues(f[1],f[2]),qh=ctReviewValues(e[1]+f[1],e[2]+f[2])-q0-q2);for(k=1,3,for(j=1,3,my(c=[q0,qh,q2][j][k]);ctReviewI=idealadd(pairnf,ctReviewI,c);ctReviewN++))))}
if(ctReviewN!=27||ctReviewI!=idealhnf(pairnf,decode6(typeProofData[2])),error("27 raw coefficients do not generate principal ideal"));
print("SUPPLEMENT full three-chart coefficient ideal generators ",ctReviewN);
ctReview47=List();
{for(idx=1,#localRows,my(row=localRows[idx],pr=idealprimedec(pairnf,47)[row[2]],md=nfmodprinit(pairnf,pr),t=-vv[1],w=row[4]-vv[2],h=ctReviewValues(t,w),I=idealhnf(pairnf,0),nrm,vals,imin,small,Abar,Bbar,Tbar,s,pt=[],hit=0);
if(!nfislocalpower(pairnf,pr,ctReviewQuartic(t,w),2)||nfislocalpower(pairnf,pr,chH,2),error("wrong exceptional local point or character"));
for(k=1,3,I=idealadd(pairnf,I,h[k]));vals=vector(3,k,nfeltval(pairnf,h[k],pr));small=vecmin(vals,&imin);nrm=vector(3,k,nfmodpr(pairnf,h[k]/h[imin],md));
if(idealval(pairnf,ctReviewI,pr)!=small,error("exceptional parity difference"));
Abar=nfmodpr(pairnf,AT,md);Bbar=nfmodpr(pairnf,BP,md);Tbar=matrix(3,3,i,j,nfmodpr(pairnf,TP[i,j],md));
for(d=0,46,my(sq=Bbar*(Abar*d^2-1)/Abar);if(!issquare(sq,&s),next);forstep(i=-1,1,2,my(Z=Tbar^-1*[i*s,1,d]~);if(nrm*Z!=0,pt=Z;hit=1;break(2))));
if(!hit,error("no transverse exceptional conic point"));listput(ctReview47,[row[2],pr[4],row[4],small,idealval(pairnf,ctReviewI,pr),hit]));}
print("SUPPLEMENT independently soluble local point and transverse conic rows ",Vec(ctReview47));
if(idealhnf(pairnf,chc)!=idealhnf(pairnf,1)||denominator(nfalgtobasis(pairnf,AT))!=1||nfeltnorm(pairnf,AT)!=-2,error("global unit or odd-unit hypotheses"));
print("SUPPLEMENT character radicand is a global integral unit and A is a unit at all odd places");
