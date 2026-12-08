#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <string>
#include <tuple>
#include <vector>
using Mask=uint64_t;
int main(int argc,char**argv){
 if(argc!=3)return 1;
 const int limit=std::stoi(argv[1]);
 std::ifstream table(argv[2],std::ios::binary);
 if(!table)return 1;
 std::vector<int> smallest(limit+1),primes;
 for(int a=2;a<=limit;++a){if(!smallest[a]){smallest[a]=a;primes.push_back(a);}
   for(int q:primes){if(q>smallest[a]||int64_t(q)*a>limit)break;smallest[a*q]=q;}}
 std::vector<int64_t> fib={0,1,1};
 while(fib.back()<=limit)fib.push_back(fib.back()+fib[fib.size()-2]);
 std::vector<std::tuple<int,int,int>> raw,offsets;
 for(int t=2;fib[t]*fib[t]<limit;++t)for(int s=2;s<int(fib.size())&&fib[s]+fib[t]*fib[t]+3<=limit;++s)
   if((fib[s]&1)||(fib[t]&1)) raw.emplace_back(fib[s]+fib[t]*fib[t],s,t);
 std::sort(raw.begin(),raw.end());
 for(auto w:raw)if(offsets.empty()||std::get<0>(offsets.back())!=std::get<0>(w))offsets.push_back(w);
 uint64_t totalEdges=0,totalWitnesses=0,covered=0;
 for(int n=5;n<=limit;++n){
  std::array<Mask,64> adj{};Mask rows=0;
  for(auto [delta,s,t]:offsets){int q=n-delta;if(q<3)break;if(smallest[q]==q){adj[s]|=Mask(1)<<t;rows|=Mask(1)<<s;++totalEdges;}}
  std::array<int,64> left{},right{};
  for(;;){
   Mask reachL=0,reachR=0,front=rows;
   std::array<int,64> parent{};
   for(int s=2;s<int(fib.size());++s)if(left[s])front&=~(Mask(1)<<s);
   reachL=front;int terminal=0;
   while(front && !terminal){
    Mask fresh=0;
    while(front && !terminal){
     const int s=__builtin_ctzll(front);front&=front-1;
     Mask newly=adj[s]&~reachR;
     while(newly){
      const int t=__builtin_ctzll(newly);newly&=newly-1;
      reachR|=Mask(1)<<t;parent[t]=s;
      if(!right[t]){terminal=t;break;}
      const Mask bit=Mask(1)<<right[t];
      if(!(reachL&bit)){fresh|=bit;reachL|=bit;}
     }
    }
    front=fresh;
   }
   if(terminal){for(int t=terminal;t;){const int s=parent[t],old=left[s];left[s]=t;right[t]=s;t=old;}continue;}
   Mask vertexLeft=rows&~reachL;
   const int upper=__builtin_popcountll(vertexLeft)+__builtin_popcountll(reachR);
   int lower=0;
   for(int s=2;s<int(fib.size());++s){
    if(!(vertexLeft&(Mask(1)<<s))&&(adj[s]&~reachR))return 4;
    if(left[s]){const int t=left[s];if(right[t]!=s||!(adj[s]&(Mask(1)<<t)))return 5;++lower;}
   }
   if(lower!=upper||table.get()!=lower)return 6;
   totalWitnesses+=lower;++covered;break;
  }
 }
 if(table.get()!=std::char_traits<char>::eof())return 7;
 std::cout<<"checked "<<covered<<" original integers, "<<totalEdges<<" genuine prime edges, "<<totalWitnesses<<" matched edges; matching and explicit minimum vertex-cover sizes agree throughout\n";
}
