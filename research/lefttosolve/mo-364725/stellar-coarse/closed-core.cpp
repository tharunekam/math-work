#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>
using namespace std;
#ifndef MIN_FACETS_AT_VERTEX
#define MIN_FACETS_AT_VERTEX 4
#endif
struct Search {
 int N,L;long long visited=0,mod2pruned=0,closed=0;vector<long long> bySize;
 vector<int> tris,ts;vector<int> triId,topId;vector<array<int,4>> sides;vector<vector<int>> above;
 vector<int> deg;vector<char> picked,forbidden;vector<int> sequence;using Bits=array<uint64_t,16>;vector<Bits> piv;vector<int> vertexDegree,edgeDegree;int vertexDeficit=0,edgeDeficit=0;
 int opens=0;
 Search(int n,int l):N(n),L(l),bySize(l+1),triId(1<<n),topId(1<<n),vertexDegree(n),edgeDegree(1<<n){
   if(n>19||n<4)abort();
   for(int v=1;v<1<<n;v++){if(popcount((unsigned)v)==3){triId[v]=tris.size();tris.push_back(v);}if(popcount((unsigned)v)==4){topId[v]=ts.size();ts.push_back(v);}}
   above.resize(tris.size());for(unsigned j=0;j<ts.size();j++){int z=ts[j];array<int,4> r{};int p=0;for(int v=z;v;v&=v-1){int t=triId[z^(v&-v)];r[p++]=t;above[t].push_back(j);}sides.push_back(r);}
   deg.resize(tris.size());picked.resize(ts.size());forbidden.resize(ts.size());piv.resize(tris.size());
 }
 int add(int t) {
   Bits x{};int maxWord=0;for(int i:sides[t]){x[i/64]|=uint64_t(1)<<(i%64);maxWord=max(maxWord,i/64);}
   int pivot;
   for(;;){while(maxWord>=0&&!x[maxWord])maxWord--;if(maxWord<0){mod2pruned++;return -1;}pivot=64*maxWord+63-countl_zero(x[maxWord]);const auto& basis=piv[pivot];if(!basis[maxWord]){piv[pivot]=x;break;}for(int q=0;q<=maxWord;q++)x[q]^=basis[q];}
   for(int v=ts[t];v;v&=v-1){int bit=v&-v,h=countr_zero((unsigned)bit);int a=vertexDegree[h]++;vertexDeficit+=a==0?MIN_FACETS_AT_VERTEX-1:a<MIN_FACETS_AT_VERTEX?-1:0;for(int w=v^(v&-v);w;w&=w-1){int e=bit|(w&-w);int b=edgeDegree[e]++;edgeDeficit+=b==0?2:b<3?-1:0;}} picked[t]=1;sequence.push_back(t);for(int i:sides[t]){if(deg[i]==0)opens++;if(deg[i]==1)opens--;deg[i]++;}return pivot;
 }
 void undo(int t,int pos){for(int v=ts[t];v;v&=v-1){int bit=v&-v,h=countr_zero((unsigned)bit);int a=--vertexDegree[h];vertexDeficit-=a==0?MIN_FACETS_AT_VERTEX-1:a<MIN_FACETS_AT_VERTEX?-1:0;for(int w=v^(v&-v);w;w&=w-1){int e=bit|(w&-w);int b=--edgeDegree[e];edgeDeficit-=b==0?2:b<3?-1:0;}}for(int i:sides[t]){deg[i]--;if(deg[i]==0)opens--;if(deg[i]==1)opens++;}picked[t]=0;sequence.pop_back();piv[pos]={};}
 void visit(int nv){
   visited++;if(!opens){if(vertexDeficit)return;closed++;bySize[sequence.size()]++;if(closed<=10){cerr<<"core ";for(int t:sequence)cerr<<ts[t]<<",";cerr<<"\n";}return;}
   int left=L-sequence.size();if(!left||opens>4*left||vertexDeficit>4*left||edgeDeficit>6*left)return;
   vector<int> best;int score=10000;int newBound=min(N,nv+1),bound=1<<newBound;
   for(unsigned i=0;i<tris.size() && tris[i]<(1<<nv);i++)if(deg[i]==1){
     vector<int> avail;
     for(int t:above[i])if(ts[t]<bound&&!picked[t]&&!forbidden[t])avail.push_back(t);
     if(avail.empty())return;
     if(int(avail.size())<score){score=avail.size();best.swap(avail);}
   }
   for(int t:best){
     int z=add(t);
     if(z>=0){visit(max(nv,int(bit_width((unsigned)ts[t]))));undo(t,z);}
     forbidden[t]=1;
   }
   for(int t:best)forbidden[t]=0;
 }
 void run(){int z=add(topId[15]);visit(4);undo(topId[15],z);}
};
int main(int argc,char**argv){
 if(argc!=3)return 2;int n=atoi(argv[1]),l=atoi(argv[2]);Search s(n,l);s.run();
 cout<<"{\"ambient_vertex_cap\":"<<n<<",\"facet_cap\":"<<l<<",\"partial_families\":"<<s.visited<<",\"mod2_dependencies_pruned\":"<<s.mod2pruned<<",\"first_closed_families\":"<<s.closed<<",\"by_top_count\":[";
 for(int i=0;i<=l;i++){if(i)cout<<",";cout<<s.bySize[i];}cout<<"]}\n";
}
