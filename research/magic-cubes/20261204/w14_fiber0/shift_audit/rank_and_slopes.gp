L=readstr("../../w14_constructive/weighted_rank4_model.tsv");d=eval(L[1]);points=vector(7,i,eval(Str("[",strjoin(strsplit(L[i+1]," "),","),"]")));p0=points[1];Q=points[4..5];K=points[4..7];E=ellinit([0,0,0,0,16*d^2]);
U=7*31*37*883*1063;
{for(i=1,2,my(x=Q[i][1],y=Q[i][2],r=sqrtnint(abs(y+4*d),3)*sign(y+4*d),s=sqrtnint(abs(y-4*d),3)*sign(y-4*d));if(r^3!=y+4*d,r=sqrtnint(abs(numerator(y+4*d)),3)*sign(y+4*d)/sqrtnint(denominator(y+4*d),3));if(s^3!=y-4*d,s=sqrtnint(abs(numerator(y-4*d)),3)*sign(y-4*d)/sqrtnint(denominator(y-4*d),3));
 if(r*s!=x,error("roots"));
 my(N=r^2+r*s+s^2,A=r+s,m=(y-p0[2])/(p0[1]-x),t=m-A,c=U^2,F=elladd(E,p0,Q[i])[2]-p0[2],z);
 if(F!=m^3-3*x*m-2*y||!ispower(F/c,3,&z),error("cube"));my(X=3*N*c*z/(U^2*t),Y=3/2*N*c*(6*N/t+3*A)/U^3);
 if(Y^2!=X^3-432*980317^2,error("source"));print("old offset ",i," roots ",[r,s]," source ",[X,Y]," cube root ",z));}
quit;
