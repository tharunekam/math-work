Ebas=dat6[1][5];ec6=vector(3,i,dat6[i][5]);sc6=vector(3,i,ec6[i].c6*Ebas.c4/(Ebas.c6*ec6[i].c4));
tagk6(i,P)=P[1]+ec6[i].a2/3-sc6[i]*x;
mdc6=x^3-Ebas.c4*x/48-Ebas.c6/864;
tags6=concat([tagk6(1,seeds6[1][1])],vector(3,i,tagk6(i,Hpts6[i])));
for(i=1,3,if(sc6[i]^2!=ec6[i].c4/Ebas.c4||sc6[i]^3!=ec6[i].c6/Ebas.c6,error("twisting scales")));for(i=1,4,my(z=polresultant(mdc6,tags6[i],x),P=if(i==1,seeds6[1][1],Hpts6[i-1]));if(z!=P[2]^2,error("Kummer norm")));
red6(e,v)=subst(lift(e),y,v);
{my(rows=List(),A=matrix(0,4));forprime(p=11,1300,if(setsearch(sNext,p)||969%p==0||poldisc(pairpoly)%p==0,next);my(rs=polrootsmod(pairpoly,p));for(i=1,#rs,my(v=rs[i],c=x^3-red6(Ebas.c4,v)*x/48-red6(Ebas.c6,v)/864,rt=polrootsmod(c,p));for(j=1,#rt,my(vals=vector(4,k,red6(subst(tags6[k],x,rt[j]),v)));if(!vecprod(vals),next);my(bits=vector(4,k,!issquare(vals[k])),N=matconcat([A;Mat(bits)]));if(matrank(Mod(N,2))>matsize(A)[1],A=N;listput(rows,[p,lift(v),lift(rt[j]),bits]))));if(#rows==4,break));print("KUMMER INDEPENDENCE ",[matsize(A)[1],Vec(rows)]);}
