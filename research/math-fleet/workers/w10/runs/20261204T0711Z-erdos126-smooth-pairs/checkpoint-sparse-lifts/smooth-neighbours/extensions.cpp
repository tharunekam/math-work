#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <functional>
#include <iostream>
#include <set>
#include <string>
#include <unordered_set>
#include <vector>
using W=uint64_t;
std::vector<W> primes={2,3,5,7,11,13,17,19,23,29,31,37};
void build(std::vector<W>&v,int k,int n,W cur,W H){
 if(k==n){v.push_back(cur);return;}for(;;){build(v,k+1,n,cur,H);if(cur>H/primes[k])break;cur*=primes[k];}
}
int main(int argc,char**argv){
 if(argc!=4&&argc!=5)return 2;
 std::ofstream neighborhoods;if(argc==5)neighborhoods.open(argv[4]);W y=std::stoull(argv[1]),cap=std::stoull(argv[2]);if(y>37||cap>1000000)return 3;
 std::ifstream f(argv[3]);W W0,d0,d1,d2,g;int parity;std::array<W,4>v;std::vector<std::array<W,4>>T;W H=2*cap;
 while(f>>W0>>d0>>d1>>d2>>parity>>g>>v[0]>>v[1]>>v[2]>>v[3]){T.push_back(v);H=std::max(H,v[3]+cap);}
 if(H>50000000000ULL)return 4;
 std::vector<W>s;build(s,0,std::upper_bound(primes.begin(),primes.end(),y)-primes.begin(),1,H);std::sort(s.begin(),s.end());
 std::unordered_set<W> units(s.begin(),s.end());
 W probes=0,singles=0,best=4,with=0,maxExt=0;
 for(unsigned i=0;i<T.size();i++){
   auto const&v=T[i];std::vector<W> ext;
   for(auto it=std::upper_bound(s.begin(),s.end(),v[0]);it!=s.end()&&*it<=v[0]+cap;it++){
     W x=*it-v[0];probes++;
     if(std::binary_search(v.begin(),v.end(),x))continue;
     if(units.count(v[1]+x)&&units.count(v[2]+x)&&units.count(v[3]+x))ext.push_back(x);
   }
   if(ext.empty())continue;
   if(neighborhoods.is_open()){neighborhoods<<i;for(W x:ext)neighborhoods<<" "<<x;neighborhoods<<"\n";}
   with++;singles+=ext.size();maxExt=std::max<W>(maxExt,ext.size());
   if(ext.size()>32)return 5;
   std::vector<uint32_t> adj(ext.size());unsigned bad=0;
   for(unsigned a=0;a<ext.size();a++)for(unsigned b=0;b<a;b++){
     if(units.count(ext[a]+ext[b])){adj[a]|=uint32_t(1)<<b;adj[b]|=uint32_t(1)<<a;}else bad++;
   }
   std::vector<W> clique,cur;
   std::function<void(uint32_t)> dfs=[&](uint32_t cand){
     if(cur.size()>clique.size())clique=cur;
     while(cand&&cur.size()+__builtin_popcount(cand)>clique.size()){
       auto v=__builtin_ctz(cand);cand&=cand-1;cur.push_back(ext[v]);dfs(cand&adj[v]);cur.pop_back();
     }
   };
   dfs(ext.size()==32?UINT32_MAX:((uint32_t(1)<<ext.size())-1));
   best=std::max<W>(best,4+clique.size());
   std::cout<<i<<" "<<ext.size()<<" "<<bad<<" "<<clique.size();for(W x:clique)std::cout<<" "<<x;std::cout<<'\n';
 }
 std::cerr<<"y="<<y<<" upper_extension="<<cap<<" tetrahedra="<<T.size()<<" smooth_integer_limit="<<H<<" candidate_probes="<<probes<<" actual_extensions="<<singles<<" with_extension="<<with<<" largest_extension_neighborhood="<<maxExt<<" exact_extension_max_plus_four="<<best<<'\n';
}
