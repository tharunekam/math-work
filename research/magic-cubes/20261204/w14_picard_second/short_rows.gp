s=readstr("opposite.gp");for(i=1,6,eval(s[i]));
E=ellinit([0,0,0,0,-432*d^2]);A=p;B=q;
{for(m=-3,3,for(n=-3,3,my(de=9*m^2-12*m*n+9*n^2);if(de==0||de>45,next);my(z=elladd(E,ellmul(E,A,m),ellmul(E,B,n)),rt=row(z),v=subst(rt,t,27));if(vecmin(v)>0,print("indices ",[m,n]," degree ",de," at 27 ",v))););}
quit;
