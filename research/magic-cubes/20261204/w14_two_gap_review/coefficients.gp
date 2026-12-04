s=readstr("universal.gp");for(i=1,3,eval(s[i]));
{prodtab=List();for(i=1,#S,for(j=i,#S,my(f=L[i]*L[j]);listput(prodtab,[S[i],S[j],numerator(f),denominator(f)])));prodtab=Vec(prodtab);}
{cnt=0;M=Map();for(i=1,#prodtab,my(v=prodtab[i]);for(j=i+1,#prodtab,my(w=prodtab[j]);if(#setintersect(Set(v[1..2]),Set(w[1..2])),next);my(h=v[3]*w[4]-v[4]*w[3]);if(!h,error("generic identity ",[v[1..2],w[1..2]]));h=h/content(h);
my(key=[abs(polcoef(h,valuation(h,r))),abs(pollead(h))]);mapput(M,key,1);cnt++));
print("equations ",cnt," distinct endpoint pairs ",#M);for(i=1,#M,print("ends ",Vec(M)[i]));}
quit;
