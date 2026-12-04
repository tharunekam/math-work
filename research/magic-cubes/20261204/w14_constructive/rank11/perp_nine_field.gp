a=197864;b=517319;M=204410303641;D=12926015307133035361168673511566270948662138660751;K=3*D/M;
F=b*(x^3+1)+3*(a-b)*x^2-3*a*x;
R=polredbest(F,1);P=R[1];th=R[2];
print("red ",P," root ",th," discriminant ",nfdisc(P)," K factors ",factor(K));
B=bnfinit(P,0);print("class group ",B.cyc," regulator ",B.reg);
write("/tmp/w14_ninefield.bnf",B);
quit;
