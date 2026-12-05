// Extend each dense eleven-vertex ordinary parent and rule out a twelve-colour score above 320.
#include <algorithm>
#include <array>
#include <bit>
#include <bitset>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;
using U = __uint128_t;
using W = uint64_t;
int first(U a) {
  W lo = W(a);
  return lo ? countr_zero(lo) : 64 + countr_zero(W(a >> 64));
}
int size128(U a) { return popcount(W(a)) + popcount(W(a >> 64)); }
void require(bool b) { if (!b) throw runtime_error("invalid certificate input or unexpected counterexample"); }
using ArcSet=bitset<132>;
struct ArcClique {
  array<ArcSet,132> neighbours{};
  uint64_t nodes=0;
  bool reaches(ArcSet pool,int need) {
    ++nodes;
    if(!need)return true;
    if(int(pool.count())<need)return false;
    array<int,132> order{}, limit{};
    int count=0, colors=0;ArcSet left=pool;
    while(left.any()) {
      ++colors;ArcSet layer=left;
      while(layer.any()) {
        int v=int(layer._Find_first());
        order[count]=v;limit[count++]=colors;
        left.reset(v);layer.reset(v);layer&=~neighbours[v];
      }
    }
    for(int i=count-1;i>=0;--i) {
      if(limit[i]<need)return false;
      int v=order[i];
      if(reaches(pool&neighbours[v],need-1))return true;
      pool.reset(v);
    }
    return false;
  }
};
struct Extension {
  static constexpr W all=(W(1)<<55)-1;
  bool old[11][11][11]{};
  int pairId[11][11]{}, oldDegree[11]{};
  W star[11]{};
  vector<W> triples;
  array<U,55> hits{};
  int parentEdges, parentArcs, maxMissing;
  long long calls=0, leaves=0, arcCalls=0, checked=0;
  Extension(const string &parent,int e,int a):parentEdges(e),parentArcs(a),maxMissing(55-(135-e)){
    int p=0;
    for(int j=1;j<11;j++) for(int i=0;i<j;i++) {
      pairId[i][j]=pairId[j][i]=p;
      star[i]|=W(1)<<p; star[j]|=W(1)<<p; ++p;
    }
    int ord=0;
    for(int i=0;i<11;i++) for(int j=i+1;j<11;j++) for(int k=j+1;k<11;k++,ord++) {
      if (parent.at(ord)=='0') continue;
      require(parent.at(ord)=='1');
      old[i][j][k]=true; oldDegree[i]++; oldDegree[j]++; oldDegree[k]++;
      int a=pairId[i][j],b=pairId[i][k],c=pairId[j][k];
      U row=U(1)<<triples.size();
      hits[a]|=row;hits[b]|=row;hits[c]|=row;
      triples.push_back((W(1)<<a)|(W(1)<<b)|(W(1)<<c));
    }
    require(int(triples.size())==e);
  }
  bool edge(int i,int j,int k,W link) const {
    if (j>k) swap(j,k);
    if (i>j) swap(i,j);
    if (j>k) swap(j,k);
    return k==11 ? bool(link>>pairId[i][j]&1) : old[i][j][k];
  }
  void inspect(W missing) {
    ++leaves;
    W link=all^missing;
    int degree=popcount(link), E=parentEdges+degree, target=321-2*E;
    // Choose the new vertex to have minimum ordinary degree, which is
    // always possible by choosing a densest ten-vertex deletion.
    for(int i=0;i<11;++i) if(oldDegree[i]+popcount(link&star[i])<degree) return;
    if(target>parentArcs+11) return;
    ++checked;
    vector<pair<int,int>> arc;
    for(int i=0;i<12;i++) for(int j=0;j<12;j++) if(i!=j) arc.emplace_back(i,j);
    ArcClique clique;
    for(int a=0;a<132;a++) for(int b=a+1;b<132;b++){
      auto [i,j]=arc[a];auto [k,l]=arc[b];
      if(i==l && j==k) continue;
      if(i==k && edge(i,j,l,link)) continue;
      clique.neighbours[a].set(b);clique.neighbours[b].set(a);
    }
    if(target<=0 || clique.reaches(ArcSet().set(),target)) {
      cerr<<"counterexample parent_edges="<<parentEdges<<" link="<<link<<" target="<<target<<"\n";
      throw runtime_error("score at least 321");
    }
    arcCalls+=clique.nodes;
  }
  void extras(W missing,W undecided,int allowance) {
    inspect(missing);
    if(!allowance) return;
    while(undecided) {
      W b=undecided & -undecided; undecided^=b;
      extras(missing|b,undecided,allowance-1);
    }
  }
  void search(U unhit,W missing,W present,int allowance) {
    ++calls;
    if(!unhit) {extras(missing,all&~(missing|present),allowance);return;}
    if(!allowance) return;
    W chosen=0, packed=0;int minSize=4,pressure=-1,lb=0;
    for(U t=unhit;t;t&=t-1){
      W available=triples[first(t)]&~present;
      int n=popcount(available);
      if(!n) return;
      if(!(available&packed)){packed|=available;if(++lb>allowance)return;}
      if(n==1){int p=countr_zero(available);search(unhit&~hits[p],missing|available,present,allowance-1);return;}
      if(n<=minSize){
        int weight=0;for(W a=available;a;a&=a-1)weight+=size128(hits[countr_zero(a)]&unhit);
        if(n<minSize||weight>pressure){chosen=available;minSize=n;pressure=weight;}
      }
    }
    while(chosen){
      W b=chosen&-chosen;chosen^=b;int p=countr_zero(b);
      search(unhit&~hits[p],missing|b,present,allowance-1);present|=b;
    }
  }
};
int main() {
  for(int e=0;e<135;e++)for(int a=0;a<=66;a++){
    int q=a/12,r=a%12;
    require(2*e+a<321 || e+12*q*(q-1)/2+r*q>220);
  }
  int parents=0;string text;long long calls=0,leaves=0,checked=0,cliques=0;
  while(cin>>text){
    require(text.size()==165);
    int e=count(text.begin(),text.end(),'1');require(e==102);
    // Eleven vertices carry at most 55 arcs without opposing directions.
    // No claimed eleven-colour arc optimum is needed as an input.
    Extension x(text,e,55);x.search((U(1)<<e)-1,0,0,x.maxMissing);
    parents++;calls+=x.calls;leaves+=x.leaves;checked+=x.checked;cliques+=x.arcCalls;
  }
  require(parents==40);
  cout<<"{\"parents\":"<<parents<<",\"search_nodes\":"<<calls<<",\"dense_links\":"<<leaves
      <<",\"arc_decisions\":"<<checked<<",\"clique_nodes\":"<<cliques<<",\"score_321\":0}\n";
}
