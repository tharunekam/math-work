#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <unordered_map>
#include <vector>

using Z=std::int64_t;
struct Vertex { int t=0,total=0,id=-1;std::array<int,6> w{},r{}; };
using Cell=std::array<Vertex,7>;
struct Test {
 int model=0,K=8,limit=10;
 std::array<int,6> arcs{};
 std::array<std::array<int,3>,20> triple{};
 std::vector<std::vector<int>> covers;
 std::unordered_map<unsigned,Z> root_cache;
 std::string tree;
 std::uint64_t nodes=0,terminal=0,jensen=0,polar_calls=0,splits=0;
 int peak=0;
 Vertex vert(int t,const std::array<int,6>&w){
  Vertex v;v.t=t;v.w=w;
  if(t==2){v.id=0;for(int x:w)v.id=v.id*3+x;}
  for(int i=0;i<6;i++){
   v.total+=w[i];int o=0;for(int b=arcs[i];b;b&=b-1)o+=w[std::countr_zero((unsigned)b)];
   v.r[i]=std::max(t-o,0);
  }
  return v;
 }
 Z polar(const Vertex&a,const Vertex&b,const Vertex&c){
  int key=-1;
  if(a.id>=0&&b.id>=0&&c.id>=0){
   std::array<int,3> s={a.id,b.id,c.id};std::sort(s.begin(),s.end());key=(s[0]*729+s[1])*729+s[2];
   if(auto it=root_cache.find(key);it!=root_cache.end())return it->second;
  }
  polar_calls++;
  Z base=-6*Z(a.t)*b.t*c.t;
  for(int i=0;i<6;i++)base+=6*(Z(a.w[i])*b.r[i]*c.r[i]+Z(b.w[i])*a.r[i]*c.r[i]+Z(c.w[i])*a.r[i]*b.r[i]);
  std::array<Z,20> face{};
  for(int f=0;f<20;f++){auto [i,j,k]=triple[f];
   face[f]=Z(a.w[i])*(Z(b.w[j])*c.w[k]+Z(b.w[k])*c.w[j])+Z(a.w[j])*(Z(b.w[i])*c.w[k]+Z(b.w[k])*c.w[i])+Z(a.w[k])*(Z(b.w[j])*c.w[i]+Z(b.w[i])*c.w[j]);}
  Z least=INT64_MAX;
  for(const auto& cover:covers){Z m=0;for(int f:cover)m+=face[f];least=std::min(least,m);}
  Z res=base+K*least;
  if(key>=0)root_cache.emplace(key,res);
  return res;
 }
 Vertex add(const Vertex&a,const Vertex&b){
  std::array<int,6> w;for(int i=0;i<6;i++)w[i]=a.w[i]+b.w[i];return vert(a.t+b.t,w);
 }
 bool certify(const Cell& v,int depth){
  ++nodes;peak=std::max(peak,depth);
  if(std::all_of(v.begin(),v.end(),[](const Vertex&q){return q.total<=2*q.t;})){tree.push_back('J');jensen++;return true;}
  bool good=true;
  for(int i=0;i<7&&good;i++)for(int j=i;j<7&&good;j++)for(int k=j;k<7&&good;k++)good=polar(v[i],v[j],v[k])>=0;
  if(good){tree.push_back('B');terminal++;return true;}
  if(depth==limit){
   std::cerr<<"unresolved "<<model<<" "<<depth;
   for(const auto& q:v){std::cerr<<" ["<<q.t;for(auto x:q.w)std::cerr<<','<<x;std::cerr<<':'<<polar(q,q,q)<<']';}
   std::cerr<<'\n';return false;
  }
  int i0=0,j0=1;Z longest=-1;
  for(int i=0;i<7;i++)for(int j=i+1;j<7;j++){
   Z ds=0;for(int k=0;k<6;k++){Z dx=v[i].w[k]-v[j].w[k];ds+=dx*dx;}
   if(ds>longest){longest=ds;i0=i;j0=j;}
  }
  Cell l,r;for(int i=0;i<7;i++)l[i]=r[i]=add(v[i],v[i]);
  l[i0]=r[j0]=add(v[i0],v[j0]);splits++;tree.push_back('S');
  return certify(l,depth+1)&&certify(r,depth+1);
 }
 int run(int first,int stop){
  int k=0;for(int i=0;i<6;i++)for(int j=i+1;j<6;j++)for(int l=j+1;l<6;l++)triple[k++]={i,j,l};
  int visited=0,failed=0;
  for(int sig=first;sig<stop;sig++){
   std::array<int,6> perm{0,1,2,3,4,5};
   do{
    Cell v;std::array<int,6>w{1,1,1,1,1,1};v[0]=vert(2,w);
    for(int i=0;i<6;i++){int j=perm[i];w[j]=sig>>j&1?2:0;v[i+1]=vert(2,w);}
    if(!certify(v,0)){failed++;if(failed==1)return 1;}visited++;
   }while(std::next_permutation(perm.begin(),perm.end()));
  }
  std::cout<<model<<" "<<K<<" "<<first<<" "<<stop<<" "<<visited<<" "<<nodes<<" "<<terminal<<" "<<jensen<<" "<<splits<<" "<<polar_calls<<" "<<peak<<std::endl;
  return 0;
 }
};
int main(int argc,char**argv){
 if(argc!=8)return 2;
 std::ifstream input(argv[1]);int code,rc=0;
 while(input>>code){
  Test p;p.model=code;p.K=std::stoi(argv[3]);p.limit=std::stoi(argv[4]);if(p.limit>12)return 3;
  for(int&i:p.arcs)input>>i;
  int sets;input>>sets;for(int i=0;i<sets;i++){int n;input>>n;std::vector<int> row(n);for(int&f:row)input>>f;p.covers.push_back(row);}
  if(std::stoi(argv[2])==code){rc=p.run(std::stoi(argv[5]),std::stoi(argv[6]));if(!rc){std::ofstream tree(argv[7],std::ios::binary);tree<<p.tree;}}
 }
 return rc;
}
