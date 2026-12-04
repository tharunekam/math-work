{
for(i=1,2,for(k=1,#outermasks[i],
 my(m=outermasks[i][k],oo=prod(j=1,24,if(bittest(m,j-1),otrans[j],1)),ju=prod(j=1,24,if(bittest(m,j-1),Jkn[j],1)));
 my(rt=nfroots(on,x^2-oo),jn=nfeltnorm(Jn,ju));
 if(!#rt,print("NONSQUARE ",[i,m]);next);
 my(sn=nfeltnorm(on,rt[1]));if(sn^2!=jn^2,error("inconsistent oriented norm"));
 print("ORIENTATION ",[i,m,sn==jn])));
}
