\\ Executed after the five transfer symbols are reconstructed by sources.gp.
\\ Use the finite infinity section on both projective charts above every S-place.
if(pollead(Vmon)!=1||poldegree(Vmon)!=4,error("unscaled infinity ordinate"));
splitCount=vector(#sNext,i,my(w=idealprimedec(pairnf,sNext[i]));for(j=1,#w,if(!sqB(dgoal,ctxB(w[j])),error("missing infinity")));#w);
if(vecmin(nfeltsign(pairnf,dgoal))<0,error("real infinity"));
print("INFINITY POINTS ",[sNext,splitCount,nfeltsign(pairnf,dgoal)]);
pairTerms=[1,2,5];
if(vecsum(vector(#pairTerms,k,2^(pairTerms[k]+3)))!=304,error("cohomology relation"));
{my(total=0);
for(i=1,#pairTerms,my(k=pairTerms[i],P=symPts[k],dat=symDat[k],a=symA[k],b=symB[k],ch=symChi[k]);
 if(ellisoncurve(dat[5],P)!=1||toOld(offNext(dat,P))!=a||toOld(dat[1])!=b,error("source divisor"));
 if(!nfeltissquare(pairnf,subst(Vmon,x,a)/dat[2])||!nfeltissquare(pairnf,subst(Vmon,x,b)/dat[2]),error("source quartic values"));
 if(!a||!b||a==b,error("degenerate ratio"));my(primes=Vec(factor(lcm(denominator(nfalgtobasis(pairnf,a)),denominator(b)))[,1]),bad=List(),bit=0);
 for(j=1,#primes,my(p=primes[j]);if(!setsearch(sNext,p),my(PP=idealprimedec(pairnf,p));for(n=1,#PP,my(w=PP[n],va=idealval(pairnf,a,w),vb=idealval(pairnf,b,w));
 if(idealval(pairnf,ch,w)%2,error("ramified character outside S"));
 if(!sqB(ch,ctxB(w))&&(min(va,0)-min(vb,0))%2,listput(bad,[p,n]);bit=1-bit))));
 print("GOOD CONTRIBUTIONS ",[k,Vec(bad),bit]);total=bitxor(total,bit));
if(total,error("unexpected Cassels Tate bit"));print("E3 CTP (b,304) BIT ",total);}
