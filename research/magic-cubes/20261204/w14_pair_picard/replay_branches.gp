roots(t)={my(f=t^4+22*t^2-135,d=4*f,a=4*(t^2-4*t+7)*(t^2+27),b=8*(t^2+27)*(t^4-6*t^3+30*t^2-98*t+81));[(b-36*d)/(6*a),(b+36*d)/(6*a)];};
W(v,b,d)=[12*d/(v-b),36*d*(v+b)/(v-b)];
{check(m,n,p,u,der)=
my(s=Mod(u,p)+Mod(1,p)*x+O(x^9),f=s^4+22*s^2-135,d=4*f,a=roots(s),b=roots(-s),lv=((s^2+11)*(f-2048)-36*d)/(6*(f+1024)),D=a[1]^3-b[1]^3);
if(polcoef(f,0)==0||polcoef(D,0)==0,error("bad residue"));
my(E=ellinit([0,0,0,0,-432*D^2]),R=elladd(E,ellmul(E,W(a[1],b[1],D),m),ellmul(E,W(a[2],b[2],D),n)));
my(F=((R[2]-36*D)/(6*R[1]))^3+lv^3-b[1]^3);
if(valuation(F,x)!=1||lift(polcoef(F,1))!=der,error("wrong series ",[m,n,p,u,der,F]));}
{L=readstr("branch_0_0.tsv");used=Set([]);maxp=0;
for(i=1,#L,my(v=eval(Str("[",strjoin(strsplit(L[i]," "),","),"]")),m=v[1],n=v[2],p=v[3]);
if(!isprime(p)||#Set([v[4],v[6],v[8]])!=3,error("bad row"));for(j=0,2,if(v[4+2*j]<0||v[4+2*j]>=p,error("bad center"));check(m,n,p,v[4+2*j],v[5+2*j]));
used=setunion(used,[[m,n]]);maxp=max(maxp,p));
expected=Set([]);for(m=-8,8,for(n=-8,8,if(1<m^2+n^2&&m^2+n^2<=68,expected=setunion(expected,[[m,n]]))));
if(used!=expected||#used!=#L,error("incomplete coefficient set"));
print("Verified ",#L," signed pairs, ",3*#L," formal first derivatives, maximum p ",maxp);}
quit;
