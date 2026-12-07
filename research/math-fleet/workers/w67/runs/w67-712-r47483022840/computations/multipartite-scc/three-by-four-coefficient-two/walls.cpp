#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <numeric>
#include <cstdlib>
#include <iostream>
#include <stdexcept>
#include <unordered_map>
#include <vector>
#ifndef RIGHT
#define RIGHT 4
#endif
constexpr int N=RIGHT, F=(N+3)*(N+2)*(N+1)/6;
using I=std::int64_t;
struct V {int t=0,id=0,sum=0;std::array<int,6>w{},raw{},pos{};};
using Cell=std::vector<V>;
struct P{
 int code,K,limit;std::array<int,3>left{};std::array<int,N>right{};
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
  bool root=false;std::uint64_t key=0;
  if(root){key=std::min(a.id,b.id);key=key*27+std::max(a.id,b.id);
   key=key*729+std::min(c.id,d.id);key=key*729+std::max(c.id,d.id);
   if(auto it=cache.find(key);it!=cache.end())return it->second;}
  polars++;I al=a.t,bl=b.t,cr=c.t,dr=d.t;
  I base=-4*al*bl*cr*dr;
  auto tangent=[](const V&u,const V&v,int i)->I{return I(u.pos[i])*v.raw[i]+I(v.pos[i])*u.raw[i]-I(u.pos[i])*v.pos[i];};
  for(int i=0;i<3;i++)base+=6*(bl*a.w[i]+al*b.w[i])*tangent(c,d,i);
  for(int j=0;j<N;j++)base+=6*(dr*c.w[j]+cr*d.w[j])*tangent(a,b,j);
  bool good=true;
  if(base<0){
   std::array<I,F> weight{};
   for(int f=0;f<F;f++){
    auto [i,j,k]=faces[f];
    if(i<3&&j<3&&k>=3)weight[f]=(dr*c.w[k-3]+cr*d.w[k-3])*(I(a.w[i])*b.w[j]+I(b.w[i])*a.w[j]);
    else if(i<3&&j>=3)weight[f]=(bl*a.w[i]+al*b.w[i])*(I(c.w[j-3])*d.w[k-3]+I(d.w[j-3])*c.w[k-3]);
   }
   for(const auto& cover:covers){
    I m=0;for(int f:cover)m+=weight[f];
    if(base+K*m<0){good=false;break;}
   }
  }
  if(root)cache.emplace(key,good);return good;
 }
 V mix(bool L,const V&a,const V&b,int x,int y){
  int t=a.t*x+b.t*y,g=t;std::array<int,6>w{};
  for(int i=0;i<(L?3:N);i++){w[i]=a.w[i]*x+b.w[i]*y;g=std::gcd(g,w[i]);}
  for(int i=0;i<(L?3:N);i++)w[i]/=g;
  if(t/g>2048)throw std::runtime_error("denominator bound");return vertex(L,t/g,w);}
 struct Edge{double d;int x,y;};
 Edge edge(const Cell&s,int n){Edge z{-1,0,0};for(int i=0;i<s.size();i++)for(int j=i+1;j<s.size();j++){
  double d=0;for(int k=0;k<n;k++){double v=double(s[i].w[k])/s[i].t-double(s[j].w[k])/s[j].t;d+=v*v;}
  if(d>z.d)z={d,i,j};}return z;}
 void cut(bool L,const Cell&s,int index,std::vector<Cell>&out){
  if(index==(L?N:3)){out.push_back(s);return;}
  for(int i=0;i<s.size();i++)if(s[i].raw[index]>0)for(int j=0;j<s.size();j++)if(s[j].raw[index]<0){
   auto u=s,v=s;u[i]=v[j]=mix(L,s[i],s[j],-s[j].raw[index],s[i].raw[index]);cut(L,u,index,out);cut(L,v,index,out);return;
  }
  cut(L,s,index+1,out);
 }
 bool verify(const Cell&l,const Cell&r,int dep){
  calls++;peak=std::max(peak,dep);bool small=true;
  for(const V&a:l)for(const V&b:r)if(I(a.sum)*b.t+I(b.sum)*a.t>2*I(a.t)*b.t)small=false;
  if(small){shortmass++;return true;}
  bool ok=true;
  for(int i=0;i<4&&ok;i++)for(int j=i;j<4&&ok;j++)for(int k=0;k<=N&&ok;k++)for(int m=k;m<=N&&ok;m++)ok=coeff(l[i],l[j],r[k],r[m]);
  if(ok){bern++;return true;}
  if(dep==limit){std::cerr<<"failed at "<<code<<" "<<K<<" depth "<<dep<<"\n";return false;}
  auto le=edge(l,3),re=edge(r,N);
  bool doLeft=le.d>=re.d;const auto&s=doLeft?l:r;auto use=doLeft?le:re;Cell u=s,v=s;
  int x=use.x,y=use.y;u[x]=v[y]=mix(doLeft,s[x],s[y],s[y].t,s[x].t);splits++;
  return doLeft?(verify(u,r,dep+1)&&verify(v,r,dep+1)):(verify(l,u,dep+1)&&verify(l,v,dep+1));
 }
 std::vector<Cell> atlas(bool L){
  int n=L?3:N;std::vector<Cell> cells;
  std::vector<int> order;for(int j=0;j<n;j++)order.push_back(j);
  do{Cell s;std::array<int,6>w{};s.push_back(vertex(L,1,w));for(int j:order){w[j]=1;s.push_back(vertex(L,1,w));}cut(L,s,0,cells);}
  while(std::next_permutation(order.begin(),order.end()));
  return cells;
 }
 int run(){
  int n=0;for(int i=0;i<3+N;i++)for(int j=i+1;j<3+N;j++)for(int k=j+1;k<3+N;k++)faces[n++]={i,j,k};
  auto la=atlas(true),ra=atlas(false);
  for(const auto&l:la)for(const auto&r:ra)if(!verify(l,r,0))return 1;
  std::cout<<code<<' '<<K<<' '<<la.size()*ra.size()<<' '<<calls<<' '<<bern<<' '<<shortmass<<' '<<splits<<' '<<polars<<' '<<peak<<std::endl;return 0;
 }
};
int main(int ac,char**av){
 if(ac!=5)return 2;std::ifstream in(av[1]);int id,wanted=std::stoi(av[2]);
 while(in>>id){P p;p.code=id;p.K=std::stoi(av[3]);p.limit=std::stoi(av[4]);if(p.limit>28)return 3;
  for(auto&x:p.left)in>>x;for(auto&x:p.right)in>>x;int nc=0;in>>nc;
  for(int j=0;j<nc;j++){int size=0;in>>size;std::vector<int> c(size);for(int&f:c)in>>f;p.covers.push_back(c);}
  if(!wanted||wanted==id){int rc=p.run();if(rc)return rc;}
 }
}
