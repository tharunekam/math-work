// Independent physical enumeration. Enumerate unlabeled embeddings by induced row comparison,
// then form the exact upset of the actual vertex masks, without using a core-word language.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
using Mask = std::uint32_t;
using Graph = std::vector<Mask>;
using Counts = std::array<std::uint64_t,6>;
int pop(Mask a) { return __builtin_popcount(a); }
int first(Mask a) { return __builtin_ctz(a); }

Graph vega(int i) {
  int n=3*i-1;
  Graph graph(n+8,0);
  auto edge=[&](int a,int b) {graph[a]|=1u<<b;graph[b]|=1u<<a;};
  for(int v=0;v<n;v++) {
    for(int d=i;d<2*i;d++) edge(v,(v+d)%n);
    for(int j=0;j<6;j++) if(v/i==j%3) edge(v,n+j);
  }
  for(int j=0;j<6;j++) {edge(n+j,n+(j+1)%6);edge(n+j,n+6+j%2);}
  edge(n+6,n+7);
  return graph;
}

Graph restrict_graph(const Graph& g,Mask mask) {
  std::vector<int> p;
  for(Mask r=mask;r;r&=r-1) p.push_back(first(r));
  Graph sub(p.size(),0);
  for(int i=0;i<(int)p.size();i++) for(int j=0;j<(int)p.size();j++)
    if((g[p[i]]>>p[j])&1) sub[i]|=1u<<j;
  return sub;
}

Graph groetzsch() {
  Graph g(11,0);
  auto e=[&](int i,int j) {g[i]|=1u<<j;g[j]|=1u<<i;};
  for(int k=0;k<5;k++) {e(k,(k+1)%5);e(k,5+(k+1)%5);e(k,5+(k+4)%5);e(k+5,10);}
  return g;
}

struct Model {
  Graph g;
  int n;
  std::uint64_t degrees;
  std::vector<std::uint64_t> neighbours;
  explicit Model(Graph h):g(h),n(h.size()),degrees(0),neighbours(n) {
    for(int i=0;i<n;i++) {
      degrees+=1ull<<(4*pop(g[i]));
      for(Mask r=g[i];r;r&=r-1) neighbours[i]+=1ull<<(4*pop(g[first(r)]));
    }
  }
};

// With at most twelve vertices each base-16 histogram digit counts degrees without carrying.
bool backtrack(const Model& target,const Graph& g,std::vector<Mask>& choices,Mask remaining) {
  if(!remaining) return true;
  int v=first(remaining);
  for(Mask r=remaining;r;r&=r-1) if(pop(choices[first(r)])<pop(choices[v])) v=first(r);
  Mask rest=remaining^(1u<<v);
  for(Mask r=choices[v];r;r&=r-1) {
    int w=first(r);std::vector<Mask> next=choices;bool ok=true;
    for(Mask q=rest;q;q&=q-1) {
      int u=first(q);
      next[u]&=((g[v]>>u)&1)?target.g[w]:~target.g[w];
      next[u]&=~(1u<<w);ok &= (next[u]!=0);
    }
    if(ok && backtrack(target,g,next,rest)) return true;
  }
  return false;
}

bool isomorphic(const Model& m,const Graph& g) {
  std::vector<Mask> a(m.n,0);
  for(int i=0;i<m.n;i++) {
    std::uint64_t key=0;
    for(Mask r=g[i];r;r&=r-1) key+=1ull<<(4*pop(g[first(r)]));
    for(int j=0;j<m.n;j++) if(m.neighbours[j]==key && pop(m.g[j])==pop(g[i])) a[i]|=1u<<j;
    if(!a[i]) return false;
  }
  return backtrack(m,g,a,(1u<<m.n)-1);
}

void check_index(int i,const std::vector<Model>& models) {
  const Graph g=vega(i);const int n=g.size();const Mask end=1u<<n;
  std::vector<std::uint8_t> excluded(end,0);
  Counts copies{};std::uint64_t examined=0,compared=0;
  for(int k:{9,11,12}) {
    for(Mask mask=(1u<<k)-1;mask<end;) {
      std::uint64_t degrees=0;
      for(Mask r=mask;r;r&=r-1) degrees+=1ull<<(4*pop(g[first(r)]&mask));
      examined++;
      for(int j=0;j<(int)models.size();j++) {
        const Model& m=models[j];
        if(m.n!=k||m.degrees!=degrees) continue;
        compared++;
        if(isomorphic(m,restrict_graph(g,mask))) {
          copies[j]++;
          excluded[mask]|=(j<4)?1:2;
        }
      }
      const Mask bit=mask&-mask, upper=mask+bit;
      mask=upper+(((mask^upper)/bit)>>2);
    }
  }
  for(Mask bit=1;bit<end;bit<<=1)
    for(Mask start=0;start<end;start+=2*bit)
      for(Mask off=0;off<bit;off++) excluded[start+bit+off]|=excluded[start+off];
  std::uint64_t circular=0,ordinary=0;
  for(auto tag:excluded) {circular+=!(tag&1);ordinary+=!(tag&2);assert(tag!=2);}
  std::uint64_t two=1ull<<i,four=two*two,eight=four*two,ii=i;
  // The 2^i coefficient can have either sign here; signed calculation is intentional.
  std::int64_t a=ii;
  std::int64_t C=(884*std::int64_t(eight)+(51*a*a+73*a+108)*std::int64_t(four)
    -(a*a*a*a-3*a*a-94*a+32)*std::int64_t(two)+64)/8;
  std::int64_t H=(506*std::int64_t(eight)+3*(5*a-2)*std::int64_t(four)
    -6*a*(a-1)*std::int64_t(two)+12)/4;
  assert(circular==std::uint64_t(C) && ordinary==std::uint64_t(H));
  std::cout<<"{\"index\":"<<i<<",\"all_supports\":"<<end<<",\"physical_subsets_tested\":"<<examined
           <<",\"exact_induced_comparisons\":"<<compared<<",\"induced_copies\":[";
  for(int j=0;j<6;j++) std::cout<<(j?",":"")<<copies[j];
  std::cout<<"],\"circular_below_three\":"<<circular<<",\"circular_three\":"<<(ordinary-circular)
           <<",\"circular_four\":"<<(end-ordinary)<<"}";
}

int main() {
  const std::vector<Mask> v13={300,312,593,579,1158,3139,4268,2384,4739,3340,4656,4768,3392};
  const std::vector<Mask> v16={2360,2416,2528,4801,4739,4615,9230,9244,25095,34104,19136,37895,26680,37312,38144,27136};
  assert(vega(2)==v13&&vega(3)==v16);
  std::vector<Model> models;
  for(const auto& source:std::vector<Graph>{restrict_graph(v13,2037),restrict_graph(v13,2041),
       restrict_graph(vega(5),1398101),restrict_graph(vega(4),241061),groetzsch(),restrict_graph(vega(4),261413)})
    models.emplace_back(source);
  std::cout<<"{\"order_of_models\":[\"2037\",\"2041\",\"ACBACBA/85\",\"ACBACB/117\",\"Groetzsch\",\"ACBAC/127\"],\"checks\":[";
  for(int i:{2,3,4,5,6}) {if(i!=2)std::cout<<",";check_index(i,models);}
  std::cout<<"]}\n";
}
