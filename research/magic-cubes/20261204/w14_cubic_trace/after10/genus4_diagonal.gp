jnum=27*(8*r-9)^3;jden=r^3*(r-1);js=[0,54000,-12288000];
{for(i=1,3,my(v=factor(jnum-js[i]*jden),roots=[]);for(k=1,matsize(v)[1],if(poldegree(v[k,1])==1,roots=concat(roots,-polcoef(v[k,1],0)/polcoef(v[k,1],1))));print(js[i]," factors ",v," rational roots ",roots);if(roots!=[[9/8],[1/2],[-1/8]][i],error("unexpected roots")));}
quit;
