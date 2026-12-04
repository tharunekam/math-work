{C=y^3-x^3+a^3-b^3;Y=Mod(y,C);d=x^3-a^3;
wp=[12*d/(x-a),36*d*(x+a)/(x-a)];wq=[12*d/(Y-b),36*d*(Y+b)/(Y-b)];
np=a^2*Y-b^2*x;dp=b*x^2-a*Y^2;nm=a^2*Y^2+a*b*x^2+b^2*x*Y;dm=a^2*x*Y+a*b*Y^2+b^2*x^2;
for(j=1,2,my(e=if(j==1,1,-1),lambda=(e*wq[2]-wp[2])/(wq[1]-wp[1]),xx=lambda^2-wp[1]-wq[1],yy=lambda*(wp[1]-xx)-wp[2],n=if(j==1,np,nm),v=if(j==1,dp,dm));
if(yy*(n-v)!=36*d*(n+v),error("conic identity"));print("generic conic for sign ",e," equals the exact chord ordinate"));}
quit;
