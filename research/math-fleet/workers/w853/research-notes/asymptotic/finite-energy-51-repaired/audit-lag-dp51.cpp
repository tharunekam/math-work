#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <utility>
#include <vector>
using namespace std;
using i64=int64_t; using u64=uint64_t;
struct Edge{int from,to,label;};
struct Layer{size_t next;vector<Edge> edges;};
struct State{u64 mask;int en;};
int main(){
 int n,L,shapes,profiles;if(!(cin>>n>>L>>shapes>>profiles)||n<3||n>51||L>120||shapes>100)return 2;
 vector<int>s(shapes);for(auto&x:s)cin>>x;
 vector<i64>lo(n),hi(n);for(auto&x:lo)cin>>x;for(auto&x:hi)cin>>x;
 int r=0;while((r+1)*(r+2)<=L)++r;
 vector<Layer> graph;vector<State> states={{1,0}};
 for(int i=1;i<n;i++){
  Layer lay{};unordered_map<u64,int> ids;vector<State> next;
  for(int z=0;z<(int)states.size();z++)for(int v=max(1,i-r);v<=min(n-1,i+r);v++){
   if((states[z].mask>>v)&1)continue;u64 mask=states[z].mask|(u64(1)<<v);int e=states[z].en+(i-v)*(i-v);
   if(e>L)continue;int least=e,t=i+1;for(int j=1;j<n&&least<=L;j++)if(!((mask>>j)&1)){least+=(t-j)*(t-j);++t;}if(least>L)continue;
   u64 key=(mask<<7)|e;auto[it,added]=ids.emplace(key,ids.size());if(added)next.push_back({mask,e});
   lay.edges.push_back({z,it->second,v});
  }lay.next=next.size();graph.push_back(move(lay));states=move(next);
 }
 const i64 inf=numeric_limits<i64>::max()/4;int checks=0;
 for(int p=0;p<profiles;p++){
  vector<array<i64,2>> v(n);for(auto&a:v)cin>>a[0]>>a[1];vector<i64> a(shapes,0);
  for(int d=1;d<n;d++){const auto&lay=graph[d-1];vector<i64>b(shapes*lay.next,inf);vector<i64> cost(n*shapes);
   for(int j=1;j<n;j++){i64 t=j-d,num=t*v[d][t<0];i64 term=num/100000; if(num%100000<0)--term;
    for(int k=0;k<shapes;k++)cost[j*shapes+k]=term-i64(s[k])*t*t*(s[k]>=0?hi[d]:lo[d]);
   }
   for(const auto&ed:lay.edges){const i64* old=&a[ed.from*shapes],*c=&cost[ed.label*shapes];i64* val=&b[ed.to*shapes];for(int k=0;k<shapes;k++)val[k]=min(val[k],old[k]+c[k]);}a.swap(b);
  }
  vector<int> idx(L+1,-1);for(int j=0;j<(int)states.size();j++)idx[states[j].en]=j;
  for(int k=0;k<shapes;k++)for(int e=0;e<=L;e++){string token;cin>>token;if((token=="-")!=(idx[e]<0))throw runtime_error("energy reachability");if(idx[e]>=0){if(stoll(token)!=a[idx[e]*shapes+k])throw runtime_error("minimum disagrees");checks++;}}
 }
 cout<<"{\"order\":"<<n<<",\"maximumEnergy\":"<<L<<",\"profiles\":"<<profiles<<",\"multipliers\":"<<shapes<<",\"exactExtremaCompared\":"<<checks<<"}\n";
}
