s=readstr("../w14_constructive/rank11/perp_rank2.tsv");d=eval(s[1]);
getv(z)=eval(Str("[",strjoin(strsplit(z," "),","),"]"));
g=getv(s[2]);h=getv(s[3]);E=ellinit([0,0,0,0,-432*d^2]);
height(t)={my(v=ellmul(E,t,8)[2]/(36*d),k=logint(max(abs(numerator(v)),denominator(v)),2));[(k-4)/64,(k+5)/64];};
v=height(g);w=height(h);s=height(elladd(E,g,h));H0=(s[1]-v[2]-w[2])/2;H1=(s[2]-v[1]-w[1])/2;lower=min(v[1],w[1])-max(abs(H0),abs(H1));
print("canonical diagonal intervals ",v," ",w," offdiag ",[H0,H1]," eigenvalue at least ",lower);
quit;
