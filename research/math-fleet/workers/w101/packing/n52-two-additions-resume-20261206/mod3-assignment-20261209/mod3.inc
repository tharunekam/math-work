// Exact 3x3 mixed-residue relaxation. M[x mod 3][y mod 3].
using Mat3 = array<array<int,3>,3>;
int active3(U rem){int r=0;for(U m=rem;m;m&=m-1)r+=labels[low(m)]%3==1;return r;}
int min3(Mat3 const& a){
 int sum=0;for(auto row:a)for(int n:row)sum+=n;
 int best=INT_MIN;array<int,3> p{0,1,2};
 do {best=max(best,a[0][p[0]]+a[1][p[1]]+a[2][p[2]]);}while(next_permutation(p.begin(),p.end()));
 return 3*best-sum;
}
bool reachable3(Mat3 const& a,int r){int m=min3(a);return r>=m&&(r-m)%3==0;}
Mat3 board3(B const& b){
 static const auto mask=[](){array<R,3> v{};for(int x=0;x<S;x++)v[x%3][x/64]|=bit(x%64);return v;}();
 Mat3 a{};for(int y=0;y<S;){int z=y+1;while(z<S&&b[y]==b[z])++z;
  array<int,3> xs{},ys{};for(int i=0;i<3;i++)for(int k=0;k<4;k++)xs[i]+=pop(b[y][k]&mask[i][k]);
  for(int j=0;j<3;j++)ys[j]=(z-y)/3;for(int j=0;j<(z-y)%3;j++)++ys[(y+j)%3];
  for(int i=0;i<3;i++)for(int j=0;j<3;j++)a[i][j]+=xs[i]*ys[j];y=z;
 }return a;
}
static U mod3Reject=0,mod3Checks=0;
bool mod3Line(B const& b,U rem){++mod3Checks;if(!reachable3(board3(b),active3(rem))){++mod3Reject;return false;}return true;}
