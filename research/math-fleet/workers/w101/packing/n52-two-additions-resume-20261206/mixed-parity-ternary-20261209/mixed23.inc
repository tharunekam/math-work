// Joint (2,3) and (3,2) mixed residue character relaxation.
using Sig23 = array<int,4>;
int hexnorm(int a,int b){return max({abs(a),abs(b),abs(a-b)});}
int active23(U rem){int r=0;for(U m=rem;m;m&=m-1){int n=labels[low(m)];int e=n+(n%2);r+=e%3!=0;}return r;}
bool feasible23(Sig23 const& t,int r){int d=hexnorm(t[0],t[1])+hexnorm(t[2],t[3]);return d<=r && !(d==0&&r==1);}
Sig23 board23(B const& b){
 static const auto mask=[](){array<R,6> v{};for(int x=0;x<S;x++)v[x%6][x/64]|=bit(x%64);return v;}();
 array<int,3> a{},c{};
 for(int y=0;y<S;){int z=y+1;while(z<S&&b[y]==b[z])++z;
  array<int,6> xs{},ys{};for(int i=0;i<6;i++)for(int k=0;k<4;k++)xs[i]+=pop(b[y][k]&mask[i][k]);
  for(int i=0;i<6;i++)ys[i]=(z-y)/6;for(int i=0;i<(z-y)%6;i++)++ys[(y+i)%6];
  int xp=0,yp=0;for(int i=0;i<6;i++){xp+=(i%2?-1:1)*xs[i];yp+=(i%2?-1:1)*ys[i];}
  for(int j=0;j<3;j++){a[j]+=xp*(ys[j]+ys[j+3]);c[j]+=yp*(xs[j]+xs[j+3]);}y=z;
 }
 return {a[0]-a[2],a[1]-a[2],c[0]-c[2],c[1]-c[2]};
}
static U checks23=0,reject23=0;
bool mixed23Line(B const& b,U rem){++checks23;if(!feasible23(board23(b),active23(rem))){++reject23;return false;}return true;}
