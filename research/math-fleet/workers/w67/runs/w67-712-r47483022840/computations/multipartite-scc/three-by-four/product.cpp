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
   for(const auto& cover:covers){
    I m=0;for(int f:cover)m+=weight[f];
    if(base+K*m<0){good=false;break;}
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
   std::vector<int> order;for(int j=0;j<n;j++)order.push_back(j);
   do{
    Cell s;std::array<int,6>w{};for(int j=0;j<n;j++)w[j]=1;
    s.push_back(vertex(L,2,w));
    for(int j:order){w[j]=sign>>j&1?2:0;s.push_back(vertex(L,2,w));}
    cells.push_back(s);
   }while(std::next_permutation(order.begin(),order.end()));
  }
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
 while(in>>id){P p;p.code=id;p.K=std::stoi(av[3]);p.limit=std::stoi(av[4]);if(p.limit>18)return 3;
  for(auto&x:p.left)in>>x;for(auto&x:p.right)in>>x;int nc=0;in>>nc;
  for(int j=0;j<nc;j++){int size=0;in>>size;std::vector<int> c(size);for(int&f:c)in>>f;p.covers.push_back(c);}
  if(!wanted||wanted==id){int rc=p.run();if(rc)return rc;}
 }
}
