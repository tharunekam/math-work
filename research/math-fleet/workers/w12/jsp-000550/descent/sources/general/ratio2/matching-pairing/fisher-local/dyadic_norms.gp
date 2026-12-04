localBits(a,P,pi,star)={my(v=idealval(bf,a,P),w=a/pi^v,logs=ideallog(bf,w,star),r=List());listput(r,v%2);for(i=1,#logs,if(!(star.cyc[i]%2),listput(r,logs[i]%2)));return(Vec(r));}
piDigits(n,pi)={if(!n,return(0));return(sum(k=0,logint(n,2),bittest(n,k)*pi^k));}
checkDyadic(a,b,P)={if(nfislocalpower(bf,P,a,2),return(1));
 my(rows=[9,10,11,12,13,15,16,28,44,108,858,4954,8043],pi=nfbasistoalg(bf,P[2]),e=P[3],f=P[4],dim=e*f+2,
 u=a/pi^(2*floor(idealval(bf,a,P)/2)),st=idealstar(bf,idealpow(bf,P,2*e+1),1,2),bits=matrix(0,dim));
 if(f!=1||e!=12,error("unexpected dyadic place"));
 for(i=1,#rows,my(j=rows[i]-1,n=j\8,shift=j%8-3,index=if(n<96,n,(n*1428571+378251)%2^25),t=piDigits(index,pi)*pi^shift,
 v=1-u*t^2);if(!v,error("zero norm"));bits=matconcat([bits;Mat(localBits(v,P,pi,st))]));
 if(matrank(Mod(bits,2))!=dim-1,error("incomplete local norm subgroup"));
 return(if(matrank(Mod(matconcat([bits;Mat(localBits(b,P,pi,st))]),2))==dim-1,1,-1));}
