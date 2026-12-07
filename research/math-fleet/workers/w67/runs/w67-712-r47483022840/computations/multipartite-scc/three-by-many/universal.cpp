#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <unordered_map>
#include <vector>
#ifndef RIGHT
#define RIGHT 6
#endif
constexpr int N=RIGHT, F=(N+3)*(N+2)*(N+1)/6;
using I=std::int64_t;
struct V {int t=0,id=0,sum=0;std::array<int,6>w{},raw{},pos{};};
using Cell=std::vector<V>;
struct P{
 int code=126,K,limit,ls,rs,re;std::vector<std::array<int,4>> squares;std::array<std::vector<int>,F> meet;std::array<int,3>left{};std::array<int,N>right{};
 std::array<std::array<int,3>,F>faces{};
 std::vector<std::vector<int>>covers;std::unordered_map<std::uint64_t,bool>cache;
 std::uint64_t calls=0,bern=0,shortmass=0,splits=0,polars=0;int peak=0;
 V vertex(bool L,int t,std::array<int,6> w){
  V v;v.t=t;v.w=w;for(int i=0;i<(L?3:N);i++){v.id=3*v.id+w[i];v.sum+=w[i];}
  for(int i=0;i<(L?N:3);i++){
   int mask=L?right[i]:left[i],z=t;
   for(int u=mask;u;u&=u-1)z-=w[std::countr_zero((unsigned)u)];
   v.raw[i]=z;v.pos[i]=std::max(0,z);
  }
  return v;
 }
 bool coeff(const V&a,const V&b,const V&c,const V&d){
  bool root=a.t==2&&c.t==2;std::uint64_t key=0;
  if(root){key=std::min(a.id,b.id);key=key*27+std::max(a.id,b.id);
   key=key*729+std::min(c.id,d.id);key=key*729+std::max(c.id,d.id);
   if(auto it=cache.find(key);it!=cache.end())return it->second;}
  polars++;I dl=a.t,dr=c.t;
  I base=-4*dl*dl*dr*dr;
  auto tangent=[](const V&u,const V&v,int i)->I{return I(u.pos[i])*v.raw[i]+I(v.pos[i])*u.raw[i]-I(u.pos[i])*v.pos[i];};
  for(int i=0;i<3;i++)base+=6*dl*(a.w[i]+b.w[i])*tangent(c,d,i);
  for(int j=0;j<N;j++)base+=6*dr*(c.w[j]+d.w[j])*tangent(a,b,j);
  bool good=true;
  if(base<0){
   std::array<I,F> weight{};
   for(int f=0;f<F;f++){
    auto [i,j,k]=faces[f];
    if(i<3&&j<3&&k>=3)weight[f]=dr*(c.w[k-3]+d.w[k-3])*(I(a.w[i])*b.w[j]+I(b.w[i])*a.w[j]);
    else if(i<3&&j>=3)weight[f]=dl*(a.w[i]+b.w[i])*(I(c.w[j-3])*d.w[k-3]+I(d.w[j-3])*c.w[k-3]);
   }
   std::array<I,12> least{};I sum=0;
   for(int j=0;j<12;j++){const auto& sq=squares[j];least[j]=std::min({weight[sq[0]],weight[sq[1]],weight[sq[2]],weight[sq[3]]});sum+=least[j];}
   if(2*base+K*sum<0){
    // Build a feasible pricing of rows: prices paid to square constraints may not exceed the weight of any participating face.
    bool priced=false;
    for(int row=0;row<12&&!priced;row++){
     auto residual=weight;I earned=0;
     for(int step=0;step<12;step++){
      const auto& sq=squares[(row+step)%12];
      I m=std::min({residual[sq[0]],residual[sq[1]],residual[sq[2]],residual[sq[3]]});
      earned+=m;for(int f:sq)residual[f]-=m;
     }
     priced=base+K*earned>=0;
    }
    if(!priced){
     // The exact minimum-weight square-cover recurrence.
     std::array<I,4096> memo;memo.fill(-1);memo[0]=0;
     auto best=[&](auto&& self,int mask)->I{
      I& out=memo[mask];if(out>=0)return out;
      int first=std::countr_zero((unsigned)mask);out=(I(1)<<61);
      for(int f:squares[first]){int todo=mask;for(int q:meet[f])todo&=~(1<<q);out=std::min(out,weight[f]+self(self,todo));}
      return out;
     };
     good=base+K*best(best,4095)>=0;
    }
   }
  }
  if(root)cache.emplace(key,good);return good;
 }
 V add(bool L,const V&a,const V&b){std::array<int,6>w{};for(int i=0;i<(L?3:N);i++)w[i]=a.w[i]+b.w[i];return vertex(L,a.t+b.t,w);}
 std::array<I,3> edge(const Cell& s,int n){
  I best=-1,x=0,y=0;
  for(size_t i=0;i<s.size();i++)for(size_t j=i+1;j<s.size();j++){
   I dist=0;for(int k=0;k<n;k++){I d=s[i].w[k]-s[j].w[k];dist+=d*d;}
   if(dist>best){best=dist;x=i;y=j;}
  }
  return {best,x,y};
 }
 bool verify(const Cell&l,const Cell&r,int dep){
  calls++;peak=std::max(peak,dep);int ml=0,mr=0;
  for(const V&x:l)ml=std::max(ml,x.sum);for(const V&y:r)mr=std::max(mr,y.sum);
  if(I(ml)*r[0].t+I(mr)*l[0].t<=2*I(l[0].t)*r[0].t){shortmass++;return true;}
  bool ok=true;
  for(int i=0;i<4&&ok;i++)for(int j=i;j<4&&ok;j++)for(int k=0;k<=N&&ok;k++)for(int m=k;m<=N&&ok;m++)ok=coeff(l[i],l[j],r[k],r[m]);
  if(ok){bern++;return true;}
  if(dep==limit){std::cerr<<"failed at "<<code<<" "<<K<<" depth "<<dep<<"\n";return false;}
  auto le=edge(l,3),re=edge(r,N);
  bool doLeft=le[0]*I(r[0].t)*r[0].t>=re[0]*I(l[0].t)*l[0].t;
  const auto &s=doLeft?l:r;auto use=doLeft?le:re;Cell u,v;
  for(const V&q:s)u.push_back(add(doLeft,q,q));v=u;
  u[use[1]]=v[use[2]]=add(doLeft,s[use[1]],s[use[2]]);splits++;
  return doLeft?(verify(u,r,dep+1)&&verify(v,r,dep+1)):(verify(l,u,dep+1)&&verify(l,v,dep+1));
 }
 std::vector<Cell> atlas(bool L){
  int n=L?3:N;std::vector<Cell> cells;
  for(int sign=0;sign<(1<<n);sign++){
   if(L?sign!=ls:(sign<rs||sign>=re))continue;
   std::vector<int> order;for(int j=0;j<n;j++)order.push_back(j);
   do{
    Cell s;std::array<int,6>w{};for(int j=0;j<n;j++)w[j]=1;
    s.push_back(vertex(L,2,w));
    for(int j:order){w[j]=sign>>j&1?2:0;s.push_back(vertex(L,2,w));}
    cells.push_back(s);
   }while(!L&&std::next_permutation(order.begin(),order.end()));
  }
  return cells;
 }
 int run(){
  int n=0;for(int i=0;i<3+N;i++)for(int j=i+1;j<3+N;j++)for(int k=j+1;k<3+N;k++)faces[n++]={i,j,k};
  for(int i=0;i<3;i++)for(int j=0;j<N;j++)if((j+1)>>i&1)left[i]|=1<<j;
  for(int j=0;j<N;j++)right[j]=7^(j+1);
  for(int i=0;i<3;i++)for(int j=i+1;j<3;j++)for(int h=0;h<N;h++)for(int k=h+1;k<N;k++){
   int a=left[i]>>h&1,b=left[i]>>k&1,c=left[j]>>h&1,d=left[j]>>k&1;
   if(a==d&&b==c&&a!=b){
    std::array<int,4> q{};int found=0,mask=(1<<i)|(1<<j)|(1<<(3+h))|(1<<(3+k));
    for(int f=0;f<F;f++){auto [u,v,w]=faces[f];int m=(1<<u)|(1<<v)|(1<<w);if((m&mask)==m){q[found++]=f;meet[f].push_back(squares.size());}}
    if(found!=4)throw std::runtime_error("square");squares.push_back(q);
   }
  }
  if(squares.size()!=12)throw std::runtime_error("squares");for(auto& x:meet)if(x.size()>2)throw std::runtime_error("incidence");
  auto la=atlas(true),ra=atlas(false);
  for(const auto&l:la)for(const auto&r:ra)if(!verify(l,r,0))return 1;
  std::cout<<code<<' '<<K<<' '<<la.size()*ra.size()<<' '<<calls<<' '<<bern<<' '<<shortmass<<' '<<splits<<' '<<polars<<' '<<peak<<std::endl;return 0;
 }
};
int main(int ac,char**av){
 if(ac!=6)return 2;P p;p.K=std::stoi(av[1]);p.limit=std::stoi(av[2]);p.ls=std::stoi(av[3]);p.rs=std::stoi(av[4]);p.re=std::stoi(av[5]);
 if(p.K<1||p.K>16||p.limit>18||p.limit<0||p.ls<0||p.ls>7||p.rs<0||p.re>64||p.rs>=p.re)return 3;
 return p.run();
}
