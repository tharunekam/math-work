\\ Simultaneous exact geometric contact at all four rational degree-two branch divisors.
default(parisizemax,1024000000);
a=-721/729; b=35208/729;
known=[[1,1,0],[2/9,33/9,1],[15/16,34/16,9/16]];
root3(q)={my(s);if(!ispower(abs(q),3,&s),return([]));sign(q)*s;};
restrict1(B,row)={
  my(h=row*B,N=matsize(B)[2],p=0);for(j=1,N,if(h[j],p=j;break));
  if(!p,return(B));my(C=matrix(matsize(B)[1],N-1),j0=0);
  for(j=1,N,if(j!=p,j0++;my(v=B[,j]*h[p]-B[,p]*h[j]);C[,j0]=v/content(v)));C;
};
testsection(c)={
  c=c/content(c);for(h=1,N,if(c[h],c*=sign(c[h]);break));
  if(mapisdefined(sections,c),return());mapput(sections,c,1);
  my(f=sum(h=1,N,c[h]*x^mon[h][1]*y^mon[h][2]*t^mon[h][3]));
  my(g=polresultant(y^3-1-b*t^3,f,y));g=polresultant(x^3-1-a*t^3,g,x);
  if(!g,error("zero norm"));my(ks=nfroots(,g));normroots+=#ks;
  foreach(ks,h,
    if(setsearch(Set([0,1,9/16]),h),next);
    extra++;nonbase=setunion(nonbase,Set([h]));my(r=root3(1+a*h^3),s=root3(1+b*h^3));
    if(type(r)=="t_VEC"||type(s)=="t_VEC",next);
    if(substvec(f,[x,y,t],[r,s,h])!=0,next);
    my(q=[r,s,h],roots=[2,9,33,15,16,34,9*r/h,9/h,9*s/h]);
    new=setunion(new,Set([q]));print("NEW RATIONAL COLUMN ",q," nine roots ",roots," positive distinct ",vecmin(roots)>0&&#Set(roots)==9);
  );
};
walk(K,mark,rem)={
  my(sz=matsize(K)[2]);if(!sz,return());if(sz==1,testsection(K[,1]);return());if(mark>7,return());
  my(w=if(mark<=3,1,2),prev=-1,nxt);
  for(h=0,rem\w,
    sz=matsize(K)[2];if(!sz,break);if(sz==1,testsection(K[,1]);break);
    if(sz!=prev,walk(K,mark+1,rem-h*w);prev=sz);
    K=restrict1(K,JA[mark][h+1,]);
    if(w==2&&matsize(K)[2],K=restrict1(K,JB[mark][h+1,]));
  );
};
go(d)={
  mon=List();D=9*d;JA=vector(7);JB=vector(7);sections=Map();new=[];nonbase=[];normroots=0;extra=0;
  for(i=0,min(d,2),for(j=0,min(d-i,2),for(h=0,d-i-j,listput(mon,[i,j,h]))));mon=Vec(mon);N=#mon;
  for(p=1,3,
    my([rr,ss,tt]=known[p],u=tt+z+O(z^(D+1)),r=rr*((1+a*u^3)/rr^3)^(1/3),s=ss*((1+b*u^3)/ss^3)^(1/3));
    my(fs=vector(N,i,r^mon[i][1]*s^mon[i][2]*u^mon[i][3]));
    JA[p]=matrix(D+1,N,i,j,polcoef(fs[j],i-1,z));
  );
  my(orbits=[[0,1],[1,0],[1,1],[1,2]]);
  for(j=1,4,my(o=orbits[j],phase=vector(N,n,(o[1]*mon[n][1]+o[2]*mon[n][2])%3));
     JA[j+3]=matrix(D+1,N,i,k,JA[1][i,k]*[1,0,-1][phase[k]+1]);
     JB[j+3]=matrix(D+1,N,i,k,JA[1][i,k]*[0,1,-1][phase[k]+1]));
  walk(matid(N),1,D);
  print("Degree ",d," all-seven-mark unique sections ",#Vec(sections)," rational projected roots summed ",normroots," outside baseline ",extra," distinct extraneous parameters ",nonbase," new rational points ",new);
};
go(1);
go(2);
go(3);
quit;
