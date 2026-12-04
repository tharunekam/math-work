primeSupport(z)=if(z==1,[],Vec(factor(abs(numerator(z)*denominator(z)))[,1]));
denK(z)=denominator(nfalgtobasis(pairnf,z));
supp=[2,3,5,7,71,2141];
{my(k=1,F=rt.mod);for(j=0,3,k=lcm(k,denK(polcoef(F,j,x))));for(j=0,2,k=lcm(k,denK(polcoef(lift(alpha),j,x))));for(j=1,3,my(z=[sc,poldisc(F),norm(alpha)][j]);k=lcm(k,denK(z));supp=setunion(supp,primeSupport(nfeltnorm(pairnf,z))));supp=setunion(supp,primeSupport(k));}
if(supp!=[2,3,5,7,19,47,71,101,2141],error("finite support"));print("CONIC EXCEPTIONAL SUPPORT ",supp);
sqTest(z,pr,md)={my(h);if(!z,return(0));my(v=nfeltval(pairnf,z,pr,&h));return(v%2==0&&issquare(nfmodpr(pairnf,h,md)));}
eval1(u,w)=sum(j=0,4,polcoef(g304,j,bd)*u^j*w^(4-j));
localRows=List();
{for(j=1,3,my(p=[19,47,101][j],ps=idealprimedec(pairnf,p));for(k=1,#ps,my(pr=ps[k],md=nfmodprinit(pairnf,pr));if(sqTest(chH,pr,md),next);my(ix=vecmin(vector(3,h,nfeltval(pairnf,vv[h],pr)),&ii));if(ii!=1,error("unexpected origin chart"));my(t=if(k==2,0,if(k==3,2,1)),u=-vv[1],w=t-vv[2]);if(!sqTest(eval1(u,w),pr,md),error("no point at inert exception"));listput(localRows,[p,k,pr[4],t])));}
if(Vec(localRows)!=[[47,2,1,0],[47,3,1,2],[47,5,3,1],[47,7,3,1]],error("exceptional list"));
print("FOUR INERT LOCAL POINTS ",Vec(localRows));
