\\ Independent cubed-parameter reconstruction, no old root/cover routines.
default(parisizemax,768000000);
terms=[[1,8,0,0],[20,7,1,0],[-14,7,0,1],[100,6,2,0],[-170,6,1,1],[145,6,0,2],[236,5,3,0],[-654,5,2,1],[726,5,1,2],[-470,5,0,3],[310,4,4,0],[-1210,4,3,1],[-7149,4,2,2],[7454,4,1,3],[676,4,0,4],[236,3,5,0],[-1210,3,4,1],[19532,3,3,2],[-10280,3,2,3],[-7808,3,1,4],[-470,3,0,5],[100,2,6,0],[-654,2,5,1],[-7149,2,4,2],[-10280,2,3,3],[18024,2,2,4],[-186,2,1,5],[145,2,0,6],[20,1,7,0],[-170,1,6,1],[726,1,5,2],[7454,1,4,3],[-7808,1,3,4],[-186,1,2,5],[-22,1,1,6],[-14,1,0,7],[1,0,8,0],[-14,0,7,1],[145,0,6,2],[-470,0,5,3],[676,0,4,4],[-470,0,3,5],[145,0,2,6],[-14,0,1,7],[1,0,0,8]];
cube_double(v)={my(A=v[1],B=v[2]);[B*(2*A-B)^3/(A+B)^3,A*(2*B-A)^3/(A+B)^3]};
v=Mod(1,103)*[1,z];rows=[v];
for(j=1,4,v=cube_double(v);if(j%2==0,rows=concat(rows,[v])));
{for(column=1,2,for(negative=1,3,
  my(other=select(i->i!=negative,[1,2,3]));
  my(v=[1/rows[other[1]][column],1/rows[other[2]][column],1/rows[negative][column]]);
  my(den=lcm(denominator(v[1]),lcm(denominator(v[2]),denominator(v[3]))));
  v=apply(x->x*den,v);
  my(H=sum(j=1,#terms,terms[j][1]*v[1]^terms[j][2]*v[2]^terms[j][3]*v[3]^terms[j][4]));
  my(deg=poldegree(H),gc=poldegree(gcd(H,deriv(H))),constant=lift(subst(H,z,0)));
  if(deg!=2040||gc!=0||constant==0,error("unexpected independent branch count"));
  print("column ",column," negative axis ",negative," H degree in z=u^3 ",deg," derivative gcd degree ",gc," H(0) ",constant," geometric simple u-zeros ",3*deg);
))};
quit;
