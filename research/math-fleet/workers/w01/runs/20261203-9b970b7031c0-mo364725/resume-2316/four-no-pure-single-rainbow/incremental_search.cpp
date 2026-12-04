#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <vector>
#include <unordered_set>
#include <fstream>
using M=std::uint64_t;
int bit(M x){return __builtin_ctzll(x);}
int size(M x){return __builtin_popcountll(x);}
struct Rel{M row;std::vector<M> support;};
struct Basis{M piv[48]{};int rank=0;
 bool insert(M v){while(v){int i=bit(v);if(!piv[i]){piv[i]=v;++rank;return true;}v^=piv[i];}return false;}
};
struct Search{
 M forbidden[48][48][48]{};std::vector<Rel> relations;
 std::array<std::vector<std::pair<M,M>>,48> fresh;
 std::vector<std::pair<M,M>> starts;std::vector<int> parity;
 std::unordered_set<M> result;
 long long ct,can;
 bool parity_ok(M m){int piv[4]{};int rank=0;for(;m;m&=m-1){int x=parity[bit(m)];while(x){int i=__builtin_ctz(x);if(!piv[i]){piv[i]=x;if(++rank==4)return true;break;}x^=piv[i];}}return false;}
 void enumerate(M m,M av,const Basis&basis,int n){
  ++ct;
  if(basis.rank+4==n && parity_ok(m)){++can;result.insert(m);}
  while(av){
   M b=av&-av;av-=b;int v=bit(b);M next=av;
   for(M z=m;z;z&=z-1){int i=bit(z);for(M w=z&(z-1);w;w&=w-1)next&=~forbidden[v][i][bit(w)];}
   Basis B=basis;M mm=m|b;
   for(const auto& marker:fresh[v])if(!(marker.first&~mm))B.insert(marker.second);
   enumerate(mm,next,B,n+1);
  }
 }
 void run(){
  for(size_t i=0;i<starts.size();++i){
   auto [b,upper]=starts[i];
   for(auto&f:fresh)f.clear();Basis basis;
   for(const auto&r:relations)if(r.row)for(M f:r.support)if(!(f&~upper)){
    if(!(f&~b))basis.insert(r.row);
    for(M t=f&~b;t;t&=t-1)fresh[bit(t)].emplace_back(f,r.row);
   }
   ct=can=0;
   enumerate(b,upper&~b,basis,size(b));
   std::cerr<<i<<" "<<ct<<" "<<can<<" "<<result.size()<<std::endl;
  }
  for(M m:result)std::cout<<m<<"\n";
 }
};
int main(){
 static Search s;int n,nf,nr,ns;std::cin>>n>>nf>>nr>>ns;
 for(int i=0;i<nf;i++){M x;std::cin>>x;int a[4];int j=0;for(M z=x;z;z&=z-1)a[j++]=bit(z);do{s.forbidden[a[0]][a[1]][a[2]]|=1ULL<<a[3];}while(std::next_permutation(a,a+4));}
 for(int i=0;i<nr;i++){M v;int k;std::cin>>v>>k;Rel r{v,{}};r.support.resize(k);for(M&x:r.support)std::cin>>x;s.relations.push_back(r);}
 for(int i=0;i<ns;i++){M b,m;std::cin>>b>>m;s.starts.emplace_back(b,m);}
 std::ifstream par("old-parity.txt");s.parity.resize(n);for(auto&x:s.parity)par>>x;s.run();
}
