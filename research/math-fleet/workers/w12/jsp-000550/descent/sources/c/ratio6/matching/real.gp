\\ Separate the three real pair embeddings and the smallest two-division root
\\ above each by rational cuts. Every order decision is verified by nfeltsign.
if(nr45.sign[1]!=5||pairnf.sign[1]!=3,error("real signatures"));
ych=upM(Mod(y,pairpoly));pxs=polrootsreal(pairpoly);
cutM(a,b)={my(s=1);while(floor(b*s)-ceil(a*s)<2,s*=10);return((ceil(a*s)+1)/s);}
ycuts=vector(2,j,cutM(pxs[j],pxs[j+1]));realYs=vector(3,j,select(k->(j==1||nfeltsign(nr45,ych-ycuts[j-1])[k]>0)&&(j==3||nfeltsign(nr45,ych-ycuts[j])[k]<0),[1..5]));
if(vecsort(vector(3,j,#realYs[j]))!=[1,1,3]||Set(concat(realYs))!=[1,2,3,4,5],error("wrong fibers"));
rcs=nfeltembed(nr45,rShort);targetM=List();
{for(j=1,3,my(v=realYs[j]);if(#v==1,listput(targetM,v[1]);next);my(a=vecsort(vector(#v,i,real(rcs[v[i]]))),cut=cutM(a[1],a[2]),s=nfeltsign(nr45,rShort-cut),keys=select(k->s[k]<0,v));if(#keys!=1,error("minimum not separated"));listput(targetM,keys[1]));}
if(vecmin(nfeltsign(pairnf,sc6[3]))<=0,error("different real twist order"));
ju=rnfeltreltoabs(rrnf,relM);jm=polrootsreal(fnM);jc=vector(2,j,cutM(jm[j],jm[j+1]));
jpaths=vector(5,k,my(s=select(j->(j==1||nfeltsign(nr45,ju-jc[j-1])[k]>0)&&(j==3||nfeltsign(nr45,ju-jc[j])[k]<0),[1..3]));if(#s!=1,error("matching real place"));s[1]);
sigUnits=vector(#unit6,i,nfeltsign(nfM,unit6[i]));
sigOld=vector(#older,i,nfeltsign(nr45,older[i]));
print("REAL ROWS ",vector(#targetM,i,my(k=targetM[i],keys=realYs[i]);[k,row6(vector(#unit6,j,my(s=sigUnits[j]);prod(h=1,#keys,s[jpaths[keys[h]]])*s[jpaths[k]]<0)),row6(vector(#older,j,sigOld[j][k]<0))]));
