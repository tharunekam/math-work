read("perp_nine_global_data.gp");dd=12926015307133035361168673511566270948662138660751;E0=ellinit([0,-432*dd^2]);E1=ellinit([0,16*dd^2]);
pol(c)=c[1]*x^3+c[2]*x^2*y+c[3]*x^2+c[4]*x*y^2+c[5]*x*y+c[6]*x+c[7]*y^3+c[8]*y^2+c[9]*y+c[10];
F=517319*(x^3+y^3)+3*(197864-517319)*x^2*y-3*197864*x*y^2-3*dd/204410303641;bi=ellinit(ellfromeqn(F));print("binary cover c4 ",bi.c4," sixth power c6 factor over E+ ",ispower(bi.c6/E1.c6,6));
{for(i=1,#Jf,my(c=Jf[i][3],E=ellinit(ellfromeqn(pol(c))),rt);if(E.c4!=0 || !ispower(E.c6/E0.c6,6,&rt),error("wrong Jacobian",i));if(i<=3,print("model ",i," positive change scale ",abs(rt))));}
print("all ",#Jf," ternary Jacobians rationally isomorphic to ordinary D twist");quit;
