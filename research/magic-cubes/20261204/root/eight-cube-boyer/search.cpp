// Exact necessary finite-field tests on a full rank-four Fermat curve basis.
// Model Y^2=X^3-432D^2. Lower root b=(Y-36D)/(6X).
// Required new lower entry has cube b^3-A. Poles are always retained.
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <stdexcept>
#include <vector>
#include <gmpxx.h>

using Bits=std::uint64_t;
struct Point { int x=-1,y=0; };
int mod(long long a,int p){int r=int(a%p);return r<0?r+p:r;}
bool prime(int n){if(n<2)return false;for(int d=2;d*d<=n;++d)if(n%d==0)return false;return true;}
using Qpoint=std::array<mpq_class,2>;
struct Level {
  int p,side,blocks;
  std::vector<int> left;
  std::vector<Bits> right;
  bool build(int pp,int H,long D,long A,const std::array<Qpoint,4>& src){
    p=pp;int width=2*H+1;side=width*width;blocks=(side+63)/64;
    if(D%p==0)return false;
    std::vector<int> inv(p),cube(p);inv[1]=1;
    for(int i=2;i<p;++i)inv[i]=mod(-(p/i)*inv[p%i],p);
    for(int i=0;i<p;++i)cube[mod(1LL*i*i*i,p)]=1;
    auto reduce=[&](const mpq_class& q){int b=mpz_fdiv_ui(q.get_den_mpz_t(),p);return b?mod(mpz_fdiv_ui(q.get_num_mpz_t(),p)*inv[b],p):-1;};
    int dd=D%p,aa=A%p,constant=mod(-432LL*dd*dd,p);
    std::vector<std::vector<int>> sq(p);
    for(int y=0;y<p;++y)sq[mod(1LL*y*y,p)].push_back(y);
    std::vector<Point> E(1);std::vector<int> ids(p*p,-1);
    for(int x=0;x<p;++x)for(int y:sq[mod(1LL*x*x*x+constant,p)]){ids[x*p+y]=E.size();E.push_back({x,y});}
    int order=E.size();
    auto index=[&](Point T){if(T.x<0)return 0;int j=ids[T.x*p+T.y];if(j<0)throw std::runtime_error("off curve");return j;};
    auto plus=[&](int i,int j){
      if(!i)return j;
      if(!j)return i;
      auto a=E[i],b=E[j];
      if(a.x==b.x&&mod(a.y+b.y,p)==0)return 0;
      int s=a.x==b.x?mod(3LL*a.x*a.x*inv[mod(2*a.y,p)],p):mod(1LL*(b.y-a.y)*inv[mod(b.x-a.x,p)],p);
      int x=mod(1LL*s*s-a.x-b.x,p);return index({x,mod(1LL*s*(a.x-x)-a.y,p)});
    };
    std::vector<int> sum(order*order);
    for(int i=0;i<order;++i)for(int j=0;j<order;++j)sum[i*order+j]=plus(i,j);
    std::array<std::vector<int>,4> mul;
    for(int g=0;g<4;++g){int x=reduce(src[g][0]),y=reduce(src[g][1]);if((x<0)!=(y<0))throw std::runtime_error("inconsistent reduction");int G=index({x,y});auto& v=mul[g];v.resize(width);
      for(int n=1;n<=H;++n){v[H+n]=sum[v[H+n-1]*order+G];auto T=E[v[H+n]];v[H-n]=T.x<0?0:index({T.x,mod(-T.y,p)});}}
    std::vector<int> allowed(order,1);
    for(int j=1;j<order;++j)if(E[j].x){int lower=mod(1LL*mod(E[j].y-36LL*dd,p)*inv[mod(6*E[j].x,p)],p);allowed[j]=cube[mod(1LL*lower*lower*lower-aa,p)];}
    std::vector<int> rhs;rhs.reserve(side);left.reserve(side);
    for(int i:mul[0])for(int j:mul[1])left.push_back(sum[i*order+j]);
    for(int i:mul[2])for(int j:mul[3])rhs.push_back(sum[i*order+j]);
    right.assign(order*blocks,0);
    for(int i=0;i<order;++i)for(int j=0;j<side;++j)if(allowed[sum[i*order+rhs[j]]])right[i*blocks+j/64]|=Bits(1)<<(j%64);
    return true;
  }
};
int main(int argc,char**argv){
  if(argc!=3)return 2;
  int H=std::atoi(argv[1]),np=std::atoi(argv[2]);
  if(H<1||H>500||np<1||np>100)return 2;
  long D=1147627,A=240597;
  std::array<Qpoint,4> points{{{{320268,179670348}},{{1059348,1090069092}},{{13771524,51106125564}},{{mpq_class(2703801,25),mpq_class("3297904299/125")}}}};
  for(auto P:points)if(P[1]*P[1]!=P[0]*P[0]*P[0]-mpz_class(432)*D*D)throw std::runtime_error("basis off curve");
  std::vector<Level> levels;
  for(int p=7;int(levels.size())<np;p+=6)if(prime(p)){Level t;if(t.build(p,H,D,A,points))levels.push_back(std::move(t));}
  int width=2*H+1,side=width*width,blocks=(side+63)/64;std::uint64_t hits=0;
  std::cerr<<"D "<<D<<" A "<<A<<" coefficient_bound "<<H<<" vectors "<<std::uint64_t(side)*side<<" primes";for(auto&z:levels)std::cerr<<" "<<z.p;std::cerr<<"\n";
  std::vector<const Bits*> masks(np);
  for(int i=0;i<side;++i){for(int j=0;j<np;++j)masks[j]=levels[j].right.data()+blocks*levels[j].left[i];
    for(int b=0;b<blocks;++b){Bits v=masks[0][b];for(int j=1;j<np&&v;++j)v&=masks[j][b];while(v){int k=64*b+std::countr_zero(v);if(k<side){std::cout<<i/width-H<<" "<<i%width-H<<" "<<k/width-H<<" "<<k%width-H<<"\n";++hits;}v&=v-1;}}}
  std::cerr<<"survivors "<<hits<<"\n";
}
