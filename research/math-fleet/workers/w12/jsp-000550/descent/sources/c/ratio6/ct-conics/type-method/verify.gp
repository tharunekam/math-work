read("oriented/legendre_data.gp");read("oriented/cofactor_data.gp");read("oriented/primitive/data.gp");read("oriented/reversed/data.gp");read("type-method/data.gp");
[BP,XT,YT]=apply(decode6,class308Legendre);AT=nA2;TP=matrix(3,3,i,j,decode6(primitiveData[1][3*(i-1)+j]));
Mnorm=[0,0,BP;0,-BP/AT,0;1,0,0]*TP;MB=[XT,-AT*YT,0;YT,-XT,0;0,0,BP]*Mnorm;
M308=D308*[0,0,1;1/(nsb2*tA*a308),0,0;0,nsa2/(nsb2*tA*e308),0]*MB;
ma=sum(i=1,3,decode6(typeProofData[1][i])*rt^(i-1));if(ma^2!=alpha308/(h1[1]*h2[1]),error("third squareclass"));
UC=vector(3,j,ma*sum(i=1,3,M308[i,j]*rt^(i-1)));
ellphi(z)=polcoef(lift(z),2,x)/(9*sc^2);
FQ=matrix(3,3,i,j,ellphi(h1[1]*h2[1]*UC[i]*UC[j]));HG=2*TP~*matdiagonal([AT,BP,-AT*BP])*TP;kk=FQ[1,1]/HG[1,1];if(FQ!=kk*HG||!kk||matdet(HG)!=-2,error("conic identification"));
LCT=matrix(3,3,i,j,ellphi(h2[1]*UC[i]*polcoef(h1[2],j-1,bd)));
if(!matdet(LCT),error("degenerate evaluation"));
Gdet=matrix(3,3,i,j,ellphi(h1[1]*h2[1]*phi^(i+j-2)));if(matdet(Gdet)!=-norm(h1[1]*h2[1])||!nfeltissquare(pairnf,-matdet(Gdet)),error("conic determinant squareclass"));
a2ct=polcoef(gH,4,bd);wval=Polrev(vector(5,k,ellphi(h2[1]*polcoef(h1[3],k-1,bd))),bd);
if(wval!=16*a2ct*g304/9||!nfeltissquare(pairnf,a2ct/chH),error("dual functional norm"));
print("FISHER SQUARECLASS, TERNARY AND HYPERPLANE IDENTITIES ",[matsize(LCT),lift(matdet(HG))]);
[chc,cx,cy]=apply(decode6,class308Chi);[gx,gy]=apply(decode6,chiBp);
if(cx^2-AT*cy^2!=chc||gx^2-chc*gy^2!=BP||!nfeltissquare(pairnf,chc/chH),error("two norm witnesses"));
denTP=denominator(matrix(15,9,i,j,nfalgtobasis(pairnf,TP[(j-1)\3+1,(j-1)%3+1])[i]));badTP=Vec(factor(denTP)[,1]);if(badTP!=[2,3,621077860407229],error("change-of-basis denominator support"));
{for(j=1,#badTP,my(qs=idealprimedec(pairnf,badTP[j]));for(i=1,#qs,my(P=qs[i]);if(sqTest(chc,P,nfmodprinit(pairnf,P)),next);if(nfeltval(pairnf,matdet(TP),P)||vecmin(vector(9,t,nfeltval(pairnf,TP[(t-1)\3+1,(t-1)%3+1],P)))<0,error("type basis at inert place"))));}
reCT=rnfinit(pairnf,x^2-chc);neCT=nfinit(reCT);gaCT=rnfeltreltoabs(reCT,gx+gy*Mod(x,x^2-chc));aaCT=rnfeltup(reCT,AT);
if(denominator(nfalgtobasis(neCT,gaCT))!=1||nfeltnorm(neCT,gaCT)!=3*621077860407229,error("integral split-control support"));
pbCT=idealfactor(neCT,gaCT);if(matsize(pbCT)!=[2,2]||vector(2,k,[pbCT[k,1][1],pbCT[k,1][4],pbCT[k,2]])!=[[3,1,1],[621077860407229,1,1]],error("control ideals"));
if(!vecprod(vector(2,j,issquare(nfmodpr(neCT,aaCT,pbCT[j,1])))),error("A not locally square"));
dyCT=idealprimedec(pairnf,2);locCT=vector(2,k,my(q=rnfidealprimedec(reCT,dyCT[k]));if(#q!=2,error("ramified character"));vector(2,j,nfhilbert(neCT,gaCT,aaCT,q[j])));
sgCT=nfeltsign(neCT,gaCT);ssCT=nfeltsign(neCT,aaCT);negCT=sum(j=1,#sgCT,sgCT[j]<0);
if(vecmax(ssCT)!=-1||negCT%2||#sgCT!=6||locCT[1][1]!=locCT[1][2]||locCT[2][1]!=locCT[2][2],error("local orientation"));
typeCT=locCT[1][1]*locCT[2][1]*(-1)^(negCT/2);print("TYPE FACTORS ",[locCT,sgCT,negCT/2,typeCT]);
valueCT(u,w)=LCT*[w^2,w*u,u^2]~;
axsCT=[[1,0],[0,1],[-vv[1],-vv[2]]];JCT=idealhnf(pairnf,0);
{for(i=1,3,my(e=axsCT[i],v=valueCT(e[1],e[2]));for(k=1,3,JCT=idealadd(pairnf,JCT,v[k]));for(j=1,i-1,my(f=axsCT[j],t=valueCT(e[1]+f[1],e[2]+f[2])-v-valueCT(f[1],f[2]));for(k=1,3,JCT=idealadd(pairnf,JCT,t[k]))));}
if(idealhnf(pairnf,decode6(typeProofData[2]))!=JCT,error("nonprincipal content"));
p47CT=idealprimedec(pairnf,47);exceptionCT=List();
{for(j=1,#localRows,my(b=localRows[j],p=p47CT[b[2]],h=valueCT(-vv[1],b[4]-vv[2]),m=vecmin(vector(3,k,nfeltval(pairnf,h[k],p))),n=idealval(pairnf,JCT,p));listput(exceptionCT,[b[2],m,n,m-n]));}
pairCT=typeCT*(-1)^sum(j=1,#exceptionCT,exceptionCT[j][4]);if(pairCT!=1,error("unexpected sign"));
print("PRINCIPAL 27-GENERATOR IDEAL AND EXCEPTIONAL ROWS ",Vec(exceptionCT));print("E43 CTP (304,H40) MULTIPLICATIVE SIGN ",pairCT);
