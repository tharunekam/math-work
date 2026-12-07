#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <stdexcept>
#include <vector>

struct Matrix { int a,b,c,d; };
static Matrix turn(Matrix x){return {x.b,-x.a,x.d,-x.c};}
static Matrix shift(Matrix x,int s){return {x.a,x.b+s*x.a,x.c,x.d+s*x.c};}
static std::int64_t ballSize(int r){std::int64_t a=0,b=1;for(int i=0;i<r+4;i++){auto c=a+b;a=b;b=c;}return 2*a-6;}
template<class Accept> void ball(int radius,Accept accept){
 std::int64_t count=0;
 auto add=[&](Matrix x,int h){if(h<=radius){accept(x,h);count++;}};
 auto walk=[&](auto&& self,Matrix a,int h,int s)->void{
  if(h>=radius)return;
  Matrix b=shift(a,s),c=turn(b);add(b,h+1);add(c,h+2);self(self,b,h+1,s);
  if(h+2>radius)return;
  Matrix x=shift(c,s),y=turn(x);add(y,h+2);add(x,h+3);self(self,y,h+2,-s);
 };
 Matrix I{1,0,0,1};add(I,0);add(turn(I),1);walk(walk,I,0,1);walk(walk,I,0,-1);
 if(count!=ballSize(radius))throw std::runtime_error("integral ball coverage");
}
struct Record { int next; std::uint32_t row; std::uint16_t a,b; std::uint8_t depth; };
int main(int argc,char** argv){
 if(argc!=4)return 64;
 const int n=std::atoi(argv[1]),L=std::atoi(argv[2]),A=std::atoi(argv[3]),B=L-A;
 if(n<3||n>12000||A<2||A>B||A>31||B>43)throw std::runtime_error("unsupported level or radii");
 auto mod=[&](int v){int s=v%n;return s<0?s+n:s;};
 auto key=[&](int c,int d){c=mod(c);d=mod(d);return std::min(c*n+d,(c?n-c:0)*n+(d?n-d:0));};
 auto integralRow=[](int c,int d)->std::uint32_t{
  if(c<0||(!c&&d<0)){c=-c;d=-d;}
  if(c>32766||std::abs(d)>32766)return 0xffffffffu;
  return (std::uint32_t(c)<<16)|std::uint32_t(d+32767);
 };
 std::vector<int> head(std::size_t(n)*n,-1);std::vector<Record> small;small.reserve(ballSize(A));
 ball(A,[&](Matrix x,int h){const int k=key(x.c,x.d);auto r=integralRow(x.c,x.d);if(r==0xffffffffu)throw std::runtime_error("smaller row out of range");
  const int i=int(small.size());small.push_back({head[k],r,std::uint16_t(mod(x.a)),std::uint16_t(mod(x.b)),std::uint8_t(h)});head[k]=i;
 });
 std::vector<int> heights(1+n/2,L+1);std::int64_t comparisons=0,nonparabolic=0;
 ball(B,[&](Matrix y,int h){const int k=key(y.c,y.d);int j=head[k];if(j<0)return;
  const auto r=integralRow(y.c,y.d);const int a=mod(y.a),b=mod(y.b);
  for(;j>=0;j=small[j].next){const auto& x=small[j];comparisons++;if(h+x.depth>L||x.row==r)continue;nonparabolic++;
   const int v=mod(int(x.b)*a-int(x.a)*b),e=std::min(v,n-v);heights[e]=std::min(heights[e],h+int(x.depth));}
 });
 std::cout<<"{\"n\":"<<n<<",\"cap\":"<<L<<",\"smallerRadius\":"<<A<<",\"largerRadius\":"<<B<<",\"smallerBall\":"<<ballSize(A)<<",\"largerBall\":"<<ballSize(B)<<",\"bucketComparisons\":"<<comparisons<<",\"nonparabolicMatches\":"<<nonparabolic<<",\"mixed\":[";
 for(std::size_t i=0;i<heights.size();i++){if(i)std::cout<<',';std::cout<<(heights[i]<=L?heights[i]:-1);}std::cout<<"]}\n";
}
