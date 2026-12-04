s=readstr("opposite.gp");for(i=1,6,eval(s[i]));
{for(i=1,2,for(j=i+1,3,my(D=S[i][1]^3-S[j][1]^3,E=ellinit([0,0,0,0,-432*D^2]),P=W(S[i][1],S[j][1],D),Q=W(S[i][2],S[j][2],D));print("pair ",[i,j]);
for(ell=2,3,my(lines=concat([[0,1]],vector(ell,h,[1,h-1])),seen=Set([]));
forprime(p=5,300,if(p==ell,next);for(u=0,min(55,p-1),
my(g,A,B);iferr(g=subst(D,t,u);A=subst(P,t,u);B=subst(Q,t,u);if(!Mod(g,p),next);A=Mod(1,p)*A;B=Mod(1,p)*B,e,next);
my(C=ellinit([0,0,0,0,-432*g^2],p),gord=ellgroup(C)[1]);if(gord%ell,next);
for(h=1,#lines,if(setsearch(seen,h),next);my(row=lines[h],z=elladd(C,ellmul(C,A,row[1]),ellmul(C,B,row[2])));
if(ellmul(C,z,gord/ell)!=[0],seen=setunion(seen,[h]);print("ell ",ell," class ",row," excluded at t,p ",[u,p]);)));if(#seen==#lines,break));
print("ell ",ell," remaining ",select(k->!setsearch(seen,k),[1..#lines]));)));}
quit;
