lines=readstr("coefficients.log");
{rr=Map();for(i=2,#lines,my(v=eval(strsplit(lines[i],"ends ")[2]));foreach(divisors(v[1]),a,foreach(divisors(v[2]),b,if(gcd(a,b)==1,mapput(rr,a/b,1);mapput(rr,-a/b,1)))));}
{check(r)=my(d=r^3-1,E=ellinit([0,0,0,0,-432*d^2]),G=[12*(r^2+r+1),36*(r+1)*(r^2+r+1)],L=List(),map=Map(),k,s=0,good=0,tested=0);
if(!ellisoncurve(E,G),error("G invalid"));for(n=-12,12,if(!n,next);my(T=ellmul(E,G,n),l=(T[2]-36*d)/(6*T[1]),u=(T[2]+36*d)/(6*T[1]));if(u^3-l^3!=d,error("pair"));if(l*u>0,listput(L,[n,l,u])));
L=Vec(L);foreach(L,P,foreach(L,Q,if(abs(P[1])==abs(Q[1]),next);my(t=P[2]/Q[2],row=[P[2],P[3],t*Q[3]],key=[t,sign(P[2])]);
if(#Set(row)!=3,next);if(!mapisdefined(map,key),mapput(map,key,List()));my(a=mapget(map,key));listput(a,[P[1],Q[1],row]);mapput(map,key,a);tested++));
foreach(Vec(map),k,my(v=Vec(mapget(map,k)));if(#v<2,next);for(i=1,#v,for(j=i+1,#v,if(#Set(concat(v[i][3],v[j][3]))!=6,next);print("match r=",r," scale/sign=",k," rows=",[v[i][1..2],v[j][1..2]]);s++)));
[tested,s];}
{count=0;tot=[0,0];print("possible finite nonzero signed base ratios ",#rr);
foreach(Vec(rr),r0,if(abs(r0)==1,next);tot+=check(r0);count++;if(count%200==0,print("processed ",count," admissible signed nonopposite rows ",tot[1]," two-row matches ",tot[2])));
print("all base ratios ",count," admissible signed nonopposite rows ",tot[1]," non-GP two-row matches ",tot[2]);}
quit;
