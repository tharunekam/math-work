v=readstr("../w14_fiber0/weighted_model.tsv");d=eval(v[1]);E=ellinit([0,0,0,0,16*d^2]);
P=vector(7,j,apply(eval,strsplit(v[j+1]," ")));B=[P[1],P[2],P[3],P[7]];
if(!vecmin(apply(T->ellisoncurve(E,T),P)),error("curve equation"));
if(P[4]!=ellsub(E,P[2],P[1])||P[5]!=ellsub(E,P[3],P[1])||P[6]!=ellmul(E,P[1],3),error("kernel basis"));
ps=[29,59,89,179];M=matrix(4,4);
{for(i=1,#ps,my(p=ps[i],F=ellinit([0,0,0,0,16*d^2],p),R=apply(T->if(denominator(T[1])%p,ellmul(F,T*Mod(1,p),(p+1)/5),[0]),B));
 for(j=1,4,M[i,j]=if(R[j]==[0],0,elllog(F,R[j],R[1],5))););}
if(matdet(M)%5==0||ellcard(ellinit(E,11))%5==0,error("independence"));
print("Native PARI rows ",M," determinant mod5 ",matdet(M)%5," torsion ",elltors(E)," canonical regulator ",matdet(ellheightmatrix(E,B)));
{my(tr,Em=ellminimalmodel(E,&tr),bs=ellchangepoint(B,tr),raw=apply(eval,strsplit(readstr("../w14_fiber0/saturation.in")[1]," ")[2..-1]));if(raw[1..5]!=Em[1..5]||raw[6]!=4,error("model mismatch"));for(j=1,4,my(v=raw[3*j+4..3*j+6]);if(bs[j]!=v[1..2]/v[3],error("point mismatch")));print("All four minimal-model saturation inputs match independently.");}
quit;
