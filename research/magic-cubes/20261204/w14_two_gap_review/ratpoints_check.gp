readv(s)=eval(Str("[",strjoin(strsplit(s," "),","),"]"));
{L=apply(readv,readstr("height_cases.log"));A=Set(apply(readv,readstr("small_height.log")));got=Set([]);for(i=1,#L,my(v=L[i],m=v[1],M=v[2],u=v[3],H=v[4],K=if(u==6,3,27)*M^2);
my(P=hyperellratpoints(4*x^3-K,H));for(j=1,#P,my(a=numerator(P[j][1]),b=sqrtint(denominator(P[j][1])),s=abs(P[j][2]*b^3));if(b^2!=denominator(P[j][1])||denominator(s)!=1,error("coordinate"));got=setunion(got,[[m,a,b,s]])));
if(got!=A,error("disagreement",setminus(got,A),setminus(A,got)));print("independent PARI rational-point enumeration ",#L," twists ",#got," points up to sign; identical");}
quit;
