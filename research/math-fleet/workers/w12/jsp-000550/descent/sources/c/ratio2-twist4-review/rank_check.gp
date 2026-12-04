\\ The rational prime is a uniformizer in all five local factors.
reviewPs=idealprimedec(nf2,3);reviewRes=vector(#reviewPs,j,nfmodprinit(nf2,reviewPs[j]));
for(i=1,#reviewPs,if(reviewPs[i][3]!=1,error("ramified cubic check")));
reschar(z)={my(bits=0);for(j=1,#reviewPs,my(p=reviewPs[j],v=idealval(nf2,z,p),u=nfmodpr(nf2,z/3^v,reviewRes[j]));bits+=2^(2*(j-1))*(v%2+2*!issquare(u)));return(bits);}
subsp(xs)=Set(vector(2^#xs,i,my(z=0);for(j=1,#xs,if(bittest(i-1,j-1),z=bitxor(z,xs[j])));z));
tsRank=[-522,-495,-477];
for(i=1,3,if(!issquare(subst(poly2,x,tsRank[i])+O(3^80)),error("control lacks local point")));
sp0=subsp([reschar(3),reschar(-1)]);sp1=subsp(concat([reschar(3),reschar(-1)],vector(3,i,reschar(tsRank[i]-theta2))));
if(#sp1/#sp0!=8,error("dimension 3 not attained"));
live=select(k->setsearch(sp1,reschar(reps2[k+1])),[0..15]);if(live!=[0,3,4,7,8,11,12,15],error("global local-image discrepancy"));
print("RANK CHECK ",[apply(z->z[4],reviewPs),#sp0,#sp1,live]);
trialc=vector(32,i,prod(j=1,5,if(bittest(i-1,j-1),[-1,2,3,5,509][j],1)));
{my(v=List());for(i=1,3,my(t=[-9,9,18][i],k=[8,12,7][i],u=(t-theta2)/reps2[k+1],found=0);
 for(j=1,#trialc,my(z=nfroots(nf2,varhigher("squaretest",x)^2-u/trialc[j]));if(#z,if(z[1]^2*trialc[j]!=u,error("bad global square"));listput(v,[t,k,trialc[j]]);found=1;break));if(!found,error("missing global control")));
print("RANK GLOBAL CONTROLS ",Vec(v));}
