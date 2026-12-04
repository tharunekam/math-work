read("certified_weighted_3.gp");
E=ellinit([0,0,0,0,16*d^2]);K=[ellsub(E,old[2],old[1]),ellsub(E,old[3],old[1]),ellmul(E,old[1],3)];
M=ellheightmatrix(E,K);
discover()={
 my(best=10^12,S0,ind,ix);
 for(j=1,#extra,
   my(P=extra[j],t=round(matsolve(M,vector(3,i,-ellheight(E,P,K[i]))~)),Q=ellheight(E,P),g=vector(3,i,ellheight(E,P,K[i]))~);
   forvec(v=[[-2,2],[-2,2],[-2,2]],
     my(a=t+v~,h=Q+2*a~*g+a~*M*a);
     if(h<best,best=h;S0=P;for(i=1,3,S0=elladd(E,S0,ellmul(E,K[i],a[i])));ix=j;ind=a);
   );
 );print("short fourth from candidate ",ix," compatible translations ",ind~," canonical height ",best," point ",S0);S0;
};
G=discover();gs=concat(old,concat(K,[G]));
{my(s=Str(d));foreach(gs,pt,s=concat(s,Str("\n",pt[1]," ",pt[2])));my(fd=fileopen("weighted_rank4_model.tsv","w"));filewrite(fd,s);fileclose(fd);}
{my(tr,Em=ellminimalmodel(E,&tr),ps=ellchangepoint(concat(old,[G]),tr),s="shared3");for(i=1,5,s=concat(s,Str(" ",Em[i])));s=concat(s," 4");foreach(ps,pt,my(h=lcm(denominator(pt[1]),denominator(pt[2])));s=concat(s,Str(" ",pt[1]*h," ",pt[2]*h," ",h)));my(fd=fileopen("weighted_rank4_sat.in","w"));filewrite(fd,s);fileclose(fd);print("minimal change ",tr," free regulator ",matdet(ellheightmatrix(E,concat(old,[G])))," torsion ",elltors(E));}
quit;
