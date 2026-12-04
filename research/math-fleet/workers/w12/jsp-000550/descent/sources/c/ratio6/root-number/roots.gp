coefficients6=[[1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0], [0, 1, 1, 0, -1, -1, -1, 0, 1, -1, 1, 1, 1, 0, -1], [1, 0, 1, 1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0], [22632, -30886, 9527, 4528, 21835, -18206, 23112, -2437, -13832, 15659, 8287, -15631, 3787, -2642, 4062], [-24791974, 1620155, 4182309, -4592418, -3533204, 1794463, -25601, 2339664, -1123795, 2746718, -886592, 802938, -3435744, 2974069, -3338251]];
seedBasis6=[-6809301774330, 3507244587914, -6866084689413, 33457926857, -6910326289108, -5750984601074, -15742068951718, -11575433395012, -9927075491632, -6868662959854, -44159904468, -4656941175032, -4, 0, 0];
Em=ellinit(vector(5,i,nfbasistoalg(pairnf,Col(coefficients6[i]))),pairnf);
oldE=dat6[3][5];
isoScale=Em.c6*oldE.c4/(oldE.c6*Em.c4);
if(isoScale^2!=Em.c4/oldE.c4||isoScale^3!=Em.c6/oldE.c6||#nfroots(pairnf,x^2-isoScale)!=2,error("wrong elliptic model"));
dyads=idealprimedec(pairnf,2);hard=dyads[1];easy=dyads[2];
if([hard[3],hard[4],easy[3],easy[4]]!=[12,1,3,1],error("dyadic places"));
vhard(z)=idealval(pairnf,z,hard);
f=x^3+Em.b2*x^2+8*Em.b4*x+16*Em.b6;
seed=nfbasistoalg(pairnf,Col(seedBasis6));
dfv=vhard(subst(deriv(f),x,seed));fv=vhard(subst(f,x,seed));Nprec=fv-dfv;
if(fv<=2*dfv,error("Hensel condition"));
print("HENSEL ",[fv,dfv,Nprec]);
A=Em.b2+3*seed;B=3*seed^2+2*Em.b2*seed+8*Em.b4;C=A^2-4*B;
F=ellinit([0,A,0,B,0],pairnf);Fq=ellinit([0,-2*A,0,C,0],pairnf);
d1=vhard(B^2*C);d2=vhard(C^2*16*B);
if(Nprec<=2*(max(d1,d2)+hard[3]),error("Haar volume precision"));
print("HAAR PRECISION ",[Nprec,d1,d2,2*(max(d1,d2)+hard[3])+1]);

shortSq(z)={
 my(w=vhard(z),e=hard[3],n=floor(w/(2*e)),y=z/4^n);
 my(m=idealpow(pairnf,hard,2*e+1+w-2*e*n));
 my(b=nfbasistoalg(pairnf,nfeltreduce(pairnf,y,m)));
 if(vhard(b-y)<=vhard(y)+2*e,error("Hilbert squareclass approximation"));
 return(b);
}

hilRec(a,b)={
 my(places=Set(concat(idealfactor(pairnf,a)[,1]~,idealfactor(pairnf,b)[,1]~)));
 my(va=nfeltsign(pairnf,a),vb=nfeltsign(pairnf,b),inf=prod(j=1,#va,if(va[j]<0&&vb[j]<0,-1,1)));
 my(other2=nfhilbert(pairnf,a,b,easy),odds=List(),odd=1);
 for(j=1,#places,my(P=places[j]);if(P[1]!=2,my(h=nfhilbert(pairnf,a,b,P));if(h!=1,listput(odds,[P[1],P[3],P[4],h]));odd*=h));
 print("HILBERT RECIPROCITY ",[inf,other2,Vec(odds),inf*other2*odd]);
 return(inf*other2*odd);
}

if(Nprec<=2*hard[3]+vecmax(apply(vhard,[A,B,C])),error("Hilbert precision"));
localA=apply(shortSq,[A,-B,-2*A,C]);
h1=hilRec(localA[1],localA[2]);h2=hilRec(localA[3],localA[4]);
statM(E,M)=[M[1],M[2],M[4],vhard(M[3][1]),vhard(E.disc),vhard(ellchangecurve(E,M[3]).disc)];
M1=statM(F,elllocalred(F,hard));M2=statM(Fq,elllocalred(Fq,hard));
if(M1[2]!=2||M2[2]!=-1,error("expected additive reductions"));
power=valuation(M2[3]/M1[3],2)+hard[4]*(M2[4]-M1[4]);
wild=(-1)^power*h1*h2;
print("WILD ISOGENY ",[apply(vhard,[A,B,C]),M1,M2,power,wild]);

ordinary(E,P,kod)={
 if(kod==1,return(1));
 if(kod>4,return(-ellap(E,P)));
 if(kod< -4,if(idealval(pairnf,E.j,P)>=0,error("potentially multiplicative"));return(nfhilbert(pairnf,-1,-E.c6,P)));
 if(kod==-1&&P[1]>=5,return(kronecker(-1,P[1])^P[4]));
 if(kod==3&&P[1]>=5,return(kronecker(-2,P[1])^P[4]));
 error("unsupported ordinary local type");
}
G=ellglobalred(Em);eps43=(-1)^vecsum(pairnf.sign);s7=1;
{for(i=1,#G[5],my(P=G[4][i,1],kod=G[5][i][2],w=if(P==hard,wild,ordinary(Em,P,kod)));eps43*=w;if(P[1]==7,s7*=w);print("LOCAL43 ",[P[1],P[3],P[4],kod,w]));}
Ezero=dat6[1][5];places7=idealprimedec(pairnf,7);s0=1;
{for(i=1,#places7,my(P=places7[i],k=elllocalred(Ezero,P)[2],w=ordinary(Ezero,P,k));s0*=w;print("LOCAL0 AT SEVEN ",[i,k,w]));}
eps0=eps43*s7*s0;
if([eps43,eps0]!=[-1,1],error("global root number"));
print("GLOBAL [43,40,0,3] ",[eps43,eps43,eps0,eps0]);
