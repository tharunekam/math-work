#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <set>
#include <stdexcept>
#include <string>
#include <vector>
using Mat=std::array<int,4>;
struct Point {Mat g; int h,mask;};
struct Right {std::uint16_t a,b,u; std::uint8_t h;};
std::vector<Point> ball(int radius) {
 std::vector<Point> v;v.push_back({{1,0,0,1},0,0});
 if(radius) v.push_back({{0,-1,1,0},1,4});
 auto grow=[&](auto&& self,int a,int b,int c,int d,int x,int y)->void {
  if(x+1<=radius){const int q=b+a,t=d+c;
   v.push_back({{a,q,c,t},x+1,1});if(x+2<=radius)v.push_back({{q,-a,t,-c},x+2,4|(y<x?2:0)});
   self(self,a,q,c,t,x+1,x+2);}
  if(y+1<=radius){const int p=a+b,s=c+d;
   if(y+2<=radius)v.push_back({{p,b,s,d},y+2,4|(x<y?1:0)});v.push_back({{b,-p,d,-s},y+1,2});
   self(self,p,b,s,d,y+2,y+1);}
 };
 grow(grow,1,0,0,1,0,1);grow(grow,0,-1,1,0,1,0);return v;
}
std::vector<Mat> directions(int radius) {
 std::vector<std::pair<Mat,int>> q={{{1,0,0,1},0}};std::set<std::pair<int,int>> seen={{1,0}};
 for(std::size_t i=0;i<q.size();i++){auto [v,h]=q[i];if(h==radius)continue;const auto [a,b,c,d]=v;
  for(Mat A:{Mat{-c,-d,a,b},Mat{a+c,b+d,c,d},Mat{a-c,b-d,c,d}}){
   if(A[2]<0||(A[2]==0&&A[0]<0))for(int& t:A)t=-t;
   if(seen.emplace(A[0],A[2]).second)q.emplace_back(A,h+1);}}
 std::vector<Mat> result;for(const auto& x:q)result.push_back(x.first);return result;
}
class Oracle {
 int n,cut,a,b;std::uint64_t recip;
 std::vector<int> row,mul,offset;
 std::vector<std::uint16_t> scale;
 std::vector<Point> left;
 std::vector<Right> right;
 int units=0;
 int small(int x)const {x%=n;return x<0?x+n:x;}
 inline unsigned reduce(unsigned x)const {
  const unsigned q=static_cast<unsigned>((recip*x)>>32),r=x-q*n;return r>=unsigned(n)?r-n:r;
 }
public:
 Oracle(int modulus,int maxDepth):n(modulus),cut(maxDepth),a(cut/2),b(cut-a),recip((std::uint64_t(1)<<32)/n),row(n*n,-1),mul(n*n),scale(n*n){
  std::vector<int> all,inv(n),cl(n),sg(n);
  for(int i=1;i<n;i++)if(std::gcd(i,n)==1){all.push_back(i);int x=i,y=n,k=1,l=0;
   while(y){int r=x/y;int xx=x-r*y,kk=k-r*l;x=y;y=xx;k=l;l=kk;}inv[i]=small(k);
   if(i<=n-i){cl[i]=cl[n-i]=units++;sg[n-i]=(i!=n-i);}}
  for(int u:all)for(int v:all){int t=u*inv[v]%n;mul[u*n+v]=(cl[t]*n+1)*(sg[t]?-1:1);}
  int num=0;for(int x=0;x<n;x++)for(int y=0;y<n;y++){
   if(row[x*n+y]>=0||std::gcd(std::gcd(x,y),n)!=1)continue;
   for(int u:all){const int k=(u*x%n)*n+u*y%n;if(row[k]>=0)throw std::runtime_error("nonfree");row[k]=num;scale[k]=u;}num++;}
  offset.assign(8*num+1,0);
  {const auto W=ball(b);std::vector<int> key(W.size());right.resize(W.size());
   for(std::size_t i=0;i<W.size();i++){const auto& z=W[i];const int k=small(z.g[2])*n+small(z.g[3]);key[i]=8*row[k]+z.mask;offset[key[i]+1]++;}
   std::partial_sum(offset.begin(),offset.end(),offset.begin());auto pos=offset;
   for(std::size_t i=0;i<W.size();i++){const auto& z=W[i];const int k=small(z.g[2])*n+small(z.g[3]);right[pos[key[i]]++]={std::uint16_t(small(z.g[0])),std::uint16_t(small(z.g[1])),scale[k],std::uint8_t(z.h)};}}
  left=ball(a);
 }
 int line(int x,int y)const{return row[small(x)*n+small(y)];}
 std::array<std::uint64_t,4> counts(const Mat& L,std::vector<int>* masses=nullptr,std::vector<int>* signedPure=nullptr,std::vector<std::uint8_t>* complete=nullptr)const {
  std::vector<std::uint8_t> out(units*n,std::uint8_t(cut+1));std::uint64_t pairs=0;
  const int id0=row[1],u0=scale[1],n2=n*n;const auto [la,lb,lc,ld]=L;
  for(const Point& z:left){const auto [x,y,w,t]=z.g;
   const int k=small(-lc*x+la*w)*n+small(-lc*y+la*t),id=row[k],u=int(scale[k])*n;
   const int A=small(ld*x-lb*w),B=small(ld*y-lb*t);
   if(z.h<a){if(id!=id0)continue;const int code=mul[u+u0],v=code>0?B:small(-B),j=std::abs(code)-1+v;
    if(z.h<out[j])out[j]=z.h;continue;}
   for(int mask:{0,1,2,4,5,6})if(!(z.mask&mask)){
    const int idx=8*id+mask,stop=offset[idx+1];pairs+=stop-offset[idx];
    for(int j=offset[idx];j<stop;j++){const Right v=right[j];const int code=mul[u+v.u],t0=B*v.a-A*v.b;
     const unsigned residue=reduce(unsigned(n2+(code<0?-t0:t0)));auto& h=out[std::abs(code)-1+residue];
     const int sum=z.h+v.h;if(sum<h)h=sum;}
   }
  }
  const int start=line(la,lc)==line(1,0)?n:0;
  std::uint64_t exact=0,deep=0;for(int i=start;i<int(out.size());i++){exact+=out[i]==cut;deep+=out[i]>cut;}
  std::uint64_t pure=0;
  if(L==Mat{1,0,0,1}||L==Mat{0,-1,1,0}){
   const int distance=cut-int(la==0);
   for(int i=0;i<n;i++)pure+=out[i]==distance;
  }
  if(masses){
   masses->assign(cut+1,0);
   for(int i=start;i<int(out.size());i++)if(out[i]<=cut)(*masses)[out[i]]++;
  }
  if(signedPure){
   signedPure->assign(cut+1,0);
   if(L==Mat{1,0,0,1}||L==Mat{0,-1,1,0}){
    const int offset=int(la==0);
    for(int i=0;i<n;i++)if(out[i]+offset<=cut)(*signedPure)[out[i]+offset]++;
   }
  }
  if(complete)*complete=std::move(out);
  return {pairs,2*exact,2*deep,pure};
 }
};
#ifndef W248_BOREL_LIBRARY
int main(int argc,char** argv){
 if(argc<4){std::cerr<<"usage: borel n diameter previous-mass [direction-radius|all]"<<std::endl;return 2;}
 const int n=std::stoi(argv[1]),D=std::stoi(argv[2]);
 const bool complete=argc>4&&std::string(argv[4])=="all";
 const int radius=argc>4&&!complete?std::stoi(argv[4]):10;
 const unsigned long long threshold=std::stoull(argv[3]);
 Oracle oracle(n,D-6);std::set<int> seen;std::uint64_t sum=0,possiblePure=0,pure=0;int cnt=0;
 std::cout<<"{\"n\":"<<n<<",\"depth\":"<<D-6<<",\"threshold\":"<<threshold<<",\"charts\":[";
 auto accept=[&](const Mat& A){
  const int id=oracle.line(A[0],A[2]),op=oracle.line(A[0],-A[2]);
  if(seen.count(id))return;if(seen.count(op))throw std::runtime_error("orbit overlap");
  seen.insert(id);seen.insert(op);
  const auto [pairs,sharp,deep,p]=oracle.counts(A);possiblePure+=p;
  const int orbit=id==op?1:2;sum+=sharp*orbit;
  if(cnt++)std::cout<<",";std::cout<<"["<<A[0]<<","<<A[2]<<","<<pairs<<","<<sharp<<","<<deep<<","<<orbit<<","<<sum<<"]";
 };
 for(const Mat& A:directions(radius)){accept(A);if(sum>=threshold)break;}
 if(complete&&sum<threshold){
  pure=possiblePure;sum+=pure;
  std::vector<Mat> queue={{1,0,0,1}};std::set<int> generated={oracle.line(1,0)};
  for(std::size_t i=0;i<queue.size()&&sum<threshold;i++){
   const Mat A=queue[i];accept(A);
   const auto [a,b,c,d]=A;
   for(Mat B:{Mat{-c,-d,a,b},Mat{a+c,b+d,c,d},Mat{a-c,b-d,c,d}}){
    for(int& z:B)z=(z%n+n)%n;
    if(generated.insert(oracle.line(B[0],B[2])).second)queue.push_back(B);
   }
  }
 }
 std::cout<<"],\"sum\":"<<sum<<",\"pure\":"<<pure<<"}\n";return 0;
}

#endif
