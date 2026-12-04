L=readstr("../../w14_constructive/weighted_rank4_model.tsv");d=eval(L[1]);points=vector(7,i,eval(Str("[",strjoin(strsplit(L[i+1]," "),","),"]")));p0=points[1];Q=points[4..5];K=points[4..7];E=ellinit([0,0,0,0,16*d^2]);
U=7*31*37*883*1063;
zeros(q,p)={my(C=ellinit(E[1..5],p),R=q*Mod(1,p),S=Set([]));if(p%3==2,return(S));
 my(om=Mod(znprimroot(p),p)^((p-1)/3),B=16*d^2);
 for(j=1,2,my(s=om^j-1,roots=polrootsmod('x^3-R[1]*s^2*'x^2+4*B,p));
 foreach(roots,xx,my(f=xx^3+B,yy);if(!issquare(f,&yy),next);
 foreach([yy,-yy],v,my(P=[xx,v],T=elladd(C,R,P));if(T!=[0]&&T[2]==v,S=setunion(S,[lift(P)])))));
 S;};
{my(bad=6*d,S=Set(concat(factor(numerator(Q[1][2]-Q[2][2]))[,1],factor(numerator(Q[1][2]+Q[2][2]))[,1])));
 for(i=1,#S,my(p=S[i]);if(p<=3||bad%p==0,next);my(Z=setintersect(zeros(Q[1],p),zeros(Q[2],p)));
 if(p%3==1&&valuation(p0[2]+4*d,p)==0,Z=select(z->(z[2]+4*d)%p==0||Mod((z[2]+4*d)/(p0[2]+4*d),p)^((p-1)/3)==1,Z));print("prime ",p," centers ",Z));}
quit;
