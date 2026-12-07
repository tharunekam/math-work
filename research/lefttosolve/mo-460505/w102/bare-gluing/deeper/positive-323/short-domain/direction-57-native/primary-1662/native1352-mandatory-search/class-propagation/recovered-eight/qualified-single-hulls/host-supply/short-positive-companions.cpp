#include <algorithm>
#include <array>
#include <cstdio>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <stdexcept>
#include <unordered_set>
#include <vector>
using namespace std;
constexpr int N=2187, M=3481;
struct Witness {uint32_t k;uint16_t m,x,y,z;};
static_assert(sizeof(Witness)==12);
static uint16_t plusv[N][N],negative[N],canonical[N];
template<class T>void load(const char* path,vector<T>& a){ifstream f(path,ios::binary);f.read((char*)a.data(),a.size()*sizeof(T));if(!f||f.peek()!=EOF)throw runtime_error("indicated input size mismatches");}
void ensure(bool v){if(!v)throw runtime_error("invalid rooted geometry");}
int main(int argc,char**argv){
 ensure(argc==7);vector<uint8_t> physical(N*M),negativeSigned((N*N+7)/8);load(argv[1],physical);load(argv[2],negativeSigned);
 ifstream gain(argv[3]),fixedFile(argv[4]);ofstream proofs(argv[5],ios::binary),report(argv[6]);ensure(gain&&fixedFile&&proofs&&report);
 for(int x=0;x<N;x++)for(int y=0;y<N;y++)plusv[x][y]=(x%3+y%3)%3+3*plusv[x/3][y/3];
 for(int x=0;x<N;x++){negative[x]=plusv[x][x];canonical[x]=min<int>(x,negative[x]);}
 vector<vector<uint16_t>> interior(M),exterior(M);
 for(int i=0;i<N*M;i++){if(physical[i]==1)interior[i/N].push_back(i%N);if(physical[i]==2)exterior[i/N].push_back(i%N);}
 array<int,N> fixed;fixed.fill(-1);int axis,t;while(fixedFile>>axis>>t)fixed[axis]=t;
 int root,ng;while(gain>>root>>ng){
  ensure(root%N==0&&ng>=0);map<int,vector<int>> gains;
  for(int i=0;i<ng;i++){int id;gain>>id;ensure(id>=0&&id<N*M&&!physical[id]);gains[id/N].push_back(id%N);}
  if(negativeSigned[root/8]&(1<<(root%8)))continue;
  vector<Witness> hits;unordered_set<int> seen;long long tests=0;int fixedHits=0;
  for(auto &[m,extra]:gains){
   auto pos=interior[m];pos.insert(pos.end(),extra.begin(),extra.end());sort(pos.begin(),pos.end());ensure(adjacent_find(pos.begin(),pos.end())==pos.end());
   for(int x:extra)for(int y:pos){
    if(x==y || (!physical[m*N+y]&&x>y))continue;
    int d=canonical[plusv[x][negative[y]]];
    for(int z:exterior[m]){
     tests++;int total=plusv[plusv[x][y]][z];int e=canonical[plusv[y][negative[z]]],f=canonical[plusv[z][negative[x]]];
     int k=N*min({d,e,f})+total;
     if((negativeSigned[k/8]>>(k%8))&1)continue;
     if((fixed[d]>=0&&fixed[d]!=total)||(fixed[e]>=0&&fixed[e]!=total)||(fixed[f]>=0&&fixed[f]!=total))continue;
     if(!seen.insert(k).second)continue;
     if(fixed[d]==total || fixed[e]==total || fixed[f]==total)fixedHits++;
     hits.push_back({(uint32_t)k,(uint16_t)m,(uint16_t)x,(uint16_t)y,(uint16_t)z});
    }
   }
  }
  sort(hits.begin(),hits.end(),[](auto a,auto b){return a.k<b.k;});
  uint32_t head[2]={(uint32_t)root,(uint32_t)hits.size()};proofs.write((char*)head,8);proofs.write((char*)hits.data(),hits.size()*sizeof(Witness));proofs.flush();
  report<<root<<" "<<ng<<" "<<tests<<" "<<hits.size()<<" "<<fixedHits<<"\n";report.flush();ensure(proofs&&report);
 }
 ensure(gain.eof());return 0;
}
