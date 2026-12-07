#include <algorithm>
#include <array>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <set>
#include <stdexcept>
#include <vector>

using M=std::array<int,4>;
using I=long long;
int mod(int x,int n){x%=n;return x<0?x+n:x;}
M sub(M a,const M& b){for(int i=0;i<4;i++)a[i]-=b[i];return a;}
I minor2(const M&a,const M&b,int i,int j){return I(a[i])*b[j]-I(a[j])*b[i];}
I minor3(const M&a,const M&b,const M&c,int i,int j,int k){
 return a[i]*minor2(b,c,j,k)-a[j]*minor2(b,c,i,k)+a[k]*minor2(b,c,i,j);
}
int traceQuotient(const M&a,const M&b){
 return a[0]*b[3]+a[3]*b[0]-a[1]*b[2]-a[2]*b[1];
}
std::vector<M> ball(int radius){
 const M one={1,0,0,1};std::set<M> active{one};std::vector<M> before{one};
 for(int r=0;r<radius;r++){
  std::vector<M> after;
  for(const auto &[a,b,c,d]:before){
   const M next[]={{a,b+a,c,d+c},{a,b-a,c,d-c},{b,-a,d,-c},{-b,a,-d,c}};
   for(const auto& m:next)if(active.insert(m).second)after.push_back(m);
  }
  before.swap(after);
 }
 return {active.begin(),active.end()};
}
struct Bin{M first{},a{},b{},c{};int count=0,rank=0;};
void verify(int n,int radius){
 const auto group=ball(radius);int h=0;
 int squaredFrobenius=0;for(const auto&m:group){
  int sum=0;for(int x:m){h=std::max(h,std::abs(x));sum+=x*x;}
  squaredFrobenius=std::max(squaredFrobenius,sum);
 }
 // Frobenius norm squared bounds the operator norm squared from above.
 bool parabolic=2*squaredFrobenius+2<n;
 bool conic=48*I(h)*h*h<I(n)*n;

 std::vector<Bin> bins(n*n);
 I rows=0, evaluations=0, multi=0, planes=0, lines=0, ranksAboveTwo=0;
 int peak=0;std::vector<int> used;
 for(int u=0;u<n;u++)for(int v=0;v<n;v++)if(std::gcd(std::gcd(u,v),n)==1){
  rows++;used.clear();
  for(const auto&m:group){
   evaluations++;int key=mod(u*m[0]+v*m[2],n)*n+mod(u*m[1]+v*m[3],n);
   auto& z=bins[key];z.count++;
   if(z.count==1){z.first=m;used.push_back(key);continue;}
   M w=sub(m,z.first);if(parabolic&&traceQuotient(m,z.first)!=2)throw std::logic_error("trace");
   if(z.rank==0){z.a=w;z.rank=1;continue;}
   bool independent=false;
   for(int i=0;i<4;i++)for(int j=i+1;j<4;j++){
    auto m2=minor2(z.a,w,i,j);if(m2%n)throw std::logic_error("line residue");if(m2)independent=true;
   }
   if(!independent)continue;
   if(parabolic)throw std::logic_error("parabolic rank");
   if(z.rank==1){z.b=w;z.rank=2;continue;}
   for(int i=0;i<4;i++)for(int j=i+1;j<4;j++)for(int k=j+1;k<4;k++)
    if(auto triple=minor3(z.a,z.b,w,i,j,k)){
     if(triple%(I(n)*n))throw std::logic_error("triple congruence");
     if(conic)throw std::logic_error("plane rank");
     z.rank=3;
    }
  }
  for(auto k:used){
   auto&z=bins[k];peak=std::max(peak,z.count);multi+=z.count>1;lines+=z.rank==1;planes+=z.rank==2;ranksAboveTwo+=z.rank>=3;
   if(parabolic&&z.count>2*radius+1)throw std::logic_error("integral power span");
   z=Bin{};
  }
 }
 std::cout<<"{\"n\":"<<n<<",\"radius\":"<<radius<<",\"entryMaximum\":"<<h
 <<",\"frobeniusSquaredMaximum\":"<<squaredFrobenius<<",\"certifiedParabolic\":"<<(parabolic?"true":"false")
 <<",\"certifiedPlane\":"<<(conic?"true":"false")<<",\"signedIntegralBall\":"<<group.size()<<",\"primitiveRows\":"<<rows<<",\"markedEvaluations\":"<<evaluations
 <<",\"fibersWithMultiplicity\":"<<multi<<",\"affineLines\":"<<lines<<",\"affinePlanes\":"<<planes
 <<",\"ranksAboveTwo\":"<<ranksAboveTwo<<",\"maximumFiber\":"<<peak<<"}"<<std::endl;
}
int main(){
 for(auto [n,r]:std::vector<std::pair<int,int>>{{13,6},{17,7},{27,7},{31,3},{37,3},{60,4},{97,5},{125,5},{127,6},{128,6},{143,6},{223,7},{225,7},{251,7},{257,7},{270,7},{289,7},{327,8}})verify(n,r);
}
