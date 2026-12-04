L=readstr("../../w14_constructive/weighted_rank4_model.tsv");d=eval(L[1]);pts=vector(7,i,eval(Str("[",strjoin(strsplit(L[i+1]," "),","),"]")));p0=pts[1];K=pts[4..7];U=7*31*37*883*1063;
red(P,p)=if(P==[0]||denominator(P[1])%p==0,[0],P*Mod(1,p));
cube(a)=sqrtnint(abs(numerator(a)),3)*sign(a)/sqrtnint(denominator(a),3);
{subgroup(C,S)=my(H=Set([[0]]));for(i=1,#S,my(T=S[i],n=ellorder(C,T),old=H);for(j=1,n-1,my(R=ellmul(C,T,j));for(k=1,#old,H=setunion(H,[lift(elladd(C,R,old[k]))]))));H;}
{check(B,p,G)=my(C=ellinit([0,0,0,0,-432*B^2],p),V=ellinit([0,0,0,0,16*d^2],p),R=subgroup(C,[red(G,p)]),ys=Set(apply(z->if(z==[0],-1,z[2]),R)),H=subgroup(V,apply(s->red(s,p),K)),counts=[0,0],coef=vector(2));
for(i=1,2,my(q=K[i],r=cube(q[2]+4*d),s=cube(q[2]-4*d),n=r^2+r*s+s^2);coef[i]=Mod(1,p)*[r+s,n,3*n*B/(2*d)]);
for(j=1,#H,my(P=elladd(V,H[j],red(p0,p)),ok=1);
for(i=1,2,my(q=red(K[i],p),a=coef[i][1],n=coef[i][2],scale=coef[i][3],m,ord);
if(P==[0]||P==ellneg(V,q),ord=lift(scale*3*a),m=if(P==q,-3*q[1]^2/(2*q[2]),(q[2]-P[2])/(P[1]-q[1]));ord=if(m==a,-1,lift(scale*(6*n/(m-a)+3*a))));
ok=ok&&setsearch(ys,ord);if(ok,counts[i]++)));
print("rank one test ",[B,p,#R,#H,counts]);}
check(1190104838,103,[474247201/49,5888808182447/343]);
check(22611991922,29,[2864489744276662593/29653528804,4212413283025881814151658465/5106396967106408]);
quit;
