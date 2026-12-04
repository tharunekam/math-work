w=Mod(y,y^2+1);g=[0,1,-1,w,-w,"inf"];
br(a,b)=if(type(a)=="t_STR",1,if(type(b)=="t_STR",-1,a-b));
{n=0;for(i=1,6,for(j=i+1,6,for(k=j+1,6,for(l=k+1,6,my(r=br(g[i],g[k])*br(g[j],g[l])/(br(g[i],g[l])*br(g[j],g[k])));if(r==conj(r),n++;print("rational octahedral cross-ratio indices ",[i,j,k,l]," value ",r))))));if(n!=3,error("harmonic class enumeration"));}
t='t;f=t^5-t;A=[4*t^2,(t^2-1)^2,(t^2+1)^2];B=[4*t*(t^4+1),-(t^2-1)*(t^4+6*t^2+1),(t^2+1)*(t^4-6*t^2+1)];
{for(i=1,3,my(c=(B[i]^2-A[i]^3)/f^2,form=(3*f*deriv(A[i],t)-2*A[i]*deriv(f,t))/(6*B[i]));if(c!=[16,16,-16][i],error("octahedral map"));print("short coefficient, differential numerator ",c," ",form));}
P=t*(t^6-42*t^3-7);Q=-7*t^6-42*t^3+1;
if(P-Q!=(t-1)^3*(t^2+5*t+1)^2||gcd(P,Q)!=1,error("degree seven map"));
print("n7 branch sextic ",t^6+110*t^3+1," verified by cube sum ",(-5)^3-3*(-5));
quit;
