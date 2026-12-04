\\ Recover all eight global Kummer equalities independently of local-sample membership.
jointMasks=[3654144,9625876,10018860,3654144,9003468,15016040,13975888,6701212];
jointNf=nfinit(p45);
jointRoot=vector(2,i,my(d=qtwo[i],t0=d[1]);-(bigroot45+to45(t0*polcoef(Vpair,3)+2*t0^2))/to45(d[2]));
jointR=vector(2,i,my(h=Vec(hs43[i]),E=qtwo[i][5]);vector(#h,k,if(k==1,h[k],if(i==1&&k==3||i==2&&(k==3||k==4),ellsub(E,h[1],h[k]),h[k]))));
jointTargets=concat(vector(2,i,vector(#jointR[i],j,to45(jointR[i][j][1])-jointRoot[i])));
{
 for(j=1,8,
  my(m=jointMasks[j],b=bitand(m,2^24-1),kvec=lift(Mod(jb,2)*Mod(Col(vector(24,i,bittest(b,i-1))),2)));
  my(orig=prod(i=1,#jx,if(kvec[i],jx[i],1)),v=V45(orig),alpha=jointTargets[j]/v,w);
  if(!nfeltispower(jointNf,alpha,2,&w)||nfbasistoalg(jointNf,w)^2!=alpha,error("global control square ",j));
  print("JOINT CONTROL EXACT ",[j,m,1]));
}
