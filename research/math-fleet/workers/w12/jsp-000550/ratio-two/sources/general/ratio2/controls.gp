\\ Identify the globally represented root class, modulo rational S-scalars.
allrat=vector(32,j,prod(i=1,5,if(bittest(j-1,i-1),rat2[i],1)));
wvar=varhigher("squareroot",x);
idroot2(p,q)={my(v=9*p,w=q,h=gcd(v,w),z=(v-w*theta2)/h,ok=List());for(i=1,16,for(j=1,32,if(#nfroots(nf2,wvar^2-z/(allrat[j]*reps2[i])),listput(ok,i-1);break)));return(Vec(ok));}
for(i=1,7,my(pt=[[8,7],[1,1],[-1,1],[2,1],[-2,1],[1,2],[-1,2]][i]);print("CONTROL ",[pt,idroot2(pt[1],pt[2])]));
forprime(p=7,101,if(!setsearch(s0,p),my(r=place2(p,1));st2=setintersect(st2,r[4]);print("GOOD ",r[1]," retained ",st2)));
