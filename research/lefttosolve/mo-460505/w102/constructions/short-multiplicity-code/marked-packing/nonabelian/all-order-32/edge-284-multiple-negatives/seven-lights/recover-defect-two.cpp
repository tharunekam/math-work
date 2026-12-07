#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <unordered_map>
#include <vector>
#include <map>
using namespace std;
constexpr uint64_t mask=(1u<<21)-1;
uint64_t opposite(uint64_t x){return ((x&mask)<<21)|(x>>21);}
uint64_t add(uint64_t x,uint64_t y){uint64_t a=x&mask,b=x>>21,c=y&mask,d=y>>21;
 return ((a&~(c|d))|(c&~(a|b))|(b&d))|(((b&~(c|d))|(d&~(a|b))|(a&c))<<21);}
struct Col{int physical;uint64_t g;};
struct Triple{uint16_t a,b,c;uint64_t g;};
struct Data{vector<Triple> triples;unordered_multimap<uint64_t,int> hm;
 Data(const vector<Col>&U){int n=U.size();size_t sz=1ull*n*(n-1)*(n-2)/6;triples.reserve(sz);hm.reserve(sz+1);
  for(int a=0;a<n;a++)for(int b=a+1;b<n;b++){auto q=add(U[a].g,U[b].g);for(int c=b+1;c<n;c++){
   uint64_t v=add(q,U[c].g);hm.emplace(v,triples.size());triples.push_back({(uint16_t)a,(uint16_t)b,(uint16_t)c,v});}}}};
int main(int argc,char**argv){if(argc!=3)return 2;ifstream f(argv[1]);ofstream out(argv[2]);int id,shape,word,n;uint64_t G;
 while(f>>id>>shape>>word>>G>>n){map<int,vector<Col>>groups;for(int j=0,phys,gp;j<n;j++){uint64_t z;f>>phys>>gp>>z;groups[gp].push_back({phys,z});}uint64_t within=0,outside=0;
  auto &L=groups[0];Data A(L);
  for(const Triple&u:A.triples)for(int d=u.c+1;d<(int)L.size();d++){
   uint64_t v=add(G,opposite(add(u.g,L[d].g)));auto rg=A.hm.equal_range(v);
   for(auto it=rg.first;it!=rg.second;++it){auto t=A.triples[it->second];if(t.c>=u.a)continue;
    ++within;out<<id<<' '<<shape<<' '<<word;for(int i:{(int)t.a,(int)t.b,(int)t.c,(int)u.a,(int)u.b,(int)u.c,d})out<<' '<<L[i].physical;out<<'\n';}}
  for(const auto &kv:groups){if(kv.first==0)continue;
   const auto &U=kv.second;Data B(U);for(const Col& b:L){auto q=add(G,opposite(b.g));
    for(const Triple& t:B.triples){auto rg=B.hm.equal_range(add(q,opposite(t.g)));
     for(auto it=rg.first;it!=rg.second;++it){auto v=B.triples[it->second];if(v.c>=t.a)continue;
      ++outside;out<<id<<' '<<shape<<' '<<word<<' '<<b.physical;for(int u:{v.a,v.b,v.c,t.a,t.b,t.c})out<<' '<<U[u].physical;out<<'\n';}}}}
  cout<<id<<' '<<within<<' '<<outside<<'\n'<<flush;
 }}
