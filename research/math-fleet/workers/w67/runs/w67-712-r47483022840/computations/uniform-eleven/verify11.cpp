// Exhaust the dense 11-vertex extensions of the certified ten-vertex census.
// An ordinary parent uses the 120 colex triple bits. Its new graph link uses
// a separate 45-bit word, so its 165 ordinary bits never overflow.
#include <algorithm>
#include <array>
#include <bit>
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
struct ArcClique {
  array<U,110> neighbours{};
  long long nodes=0;
  bool reaches(U available, int required) {
    ++nodes;
    if (!required) return true;
    if (size128(available)<required) return false;
    array<int,110> vertex{}, bound{};
    int count=0, color=0;
    U uncolored=available;
    while (uncolored) {
      ++color;
      U layer=uncolored;
      while (layer) {
        int a=first(layer); U b=U(1)<<a;
        vertex[count]=a; bound[count++]=color;
        uncolored^=b; layer &= ~b & ~neighbours[a];
      }
    }
    for(int t=count-1;t>=0;--t) {
      if(bound[t]<required) return false;
      int a=vertex[t];
      if(reaches(available & neighbours[a],required-1)) return true;
      available ^= U(1)<<a;
    }
    return false;
  }
};
struct Extension {
  static constexpr W all=(W(1)<<45)-1;
  bool old[10][10][10]{};
  int pairId[10][10]{}, oldDegree[10]{};
  W star[10]{};
  vector<W> triples;
  array<U,45> hits{};
  int parentEdges, parentArcs, maxMissing;
  long long calls=0, leaves=0, arcCalls=0, checked=0;
  Extension(U parent,int e,int a):parentEdges(e),parentArcs(a),maxMissing(45-(101-e)){
    int p=0;
    for(int j=1;j<10;j++) for(int i=0;i<j;i++) {
      pairId[i][j]=pairId[j][i]=p;
      star[i]|=W(1)<<p; star[j]|=W(1)<<p; ++p;
    }
    int ord=0;
    for(int k=2;k<10;k++) for(int j=1;j<k;j++) for(int i=0;i<j;i++,ord++) {
      if ((parent>>ord&1)==0) continue;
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
    return k==10 ? bool(link>>pairId[i][j]&1) : old[i][j][k];
  }
  void inspect(W missing) {
    ++leaves;
    W link=all^missing;
    int degree=popcount(link), E=parentEdges+degree, target=245-2*E;
    // Choose the new vertex to have minimum ordinary degree, which is
    // always possible by choosing a densest ten-vertex deletion.
    for(int i=0;i<10;++i) if(oldDegree[i]+popcount(link&star[i])<degree) return;
    if(target>parentArcs+10) return;
    ++checked;
    vector<pair<int,int>> arc;
    for(int i=0;i<11;i++) for(int j=0;j<11;j++) if(i!=j) arc.emplace_back(i,j);
    ArcClique clique;
    for(int a=0;a<110;a++) for(int b=a+1;b<110;b++){
      auto [i,j]=arc[a];auto [k,l]=arc[b];
      if(i==l && j==k) continue;
      if(i==k && edge(i,j,l,link)) continue;
      clique.neighbours[a]|=U(1)<<b;clique.neighbours[b]|=U(1)<<a;
    }
    if(target<=0 || clique.reaches((U(1)<<110)-1,target)) {
      cerr<<"counterexample parent_edges="<<parentEdges<<" link="<<link<<" target="<<target<<"\n";
      throw runtime_error("score at least 245");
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
int main(int argc,char **argv){
  int lo=argc>=2?stoi(argv[1]):0, hi=argc>=3?stoi(argv[2]):1174;
  require(lo>=0 && lo<hi && hi<=1174);
  for(int e=0;e<=100;e++) for(int a=0;a<=55;a++) {
    int q=a/11,r=a%11;
    require(a+2*e<245 || e+11*q*(q-1)/2+r*q>165);
  }
  int n=0,processed=0;
  long long calls=0,leaves=0,arcCalls=0,checked=0;
  string s;int e,a;
  while(cin>>s>>e>>a){
    int i=n++;if(i<lo||i>=hi) continue;
    U mask=0;for(char c:s){require(c>='0'&&c<='9');mask=10*mask+c-'0';}
    require(size128(mask)==e && e>=74 && e<=75);
    Extension x(mask,e,a);x.search((U(1)<<e)-1,0,0,x.maxMissing);
    ++processed;calls+=x.calls;leaves+=x.leaves;arcCalls+=x.arcCalls;checked+=x.checked;
  }
  require(n==1174 && processed==hi-lo);
  cout<<"{\"first\":"<<lo<<",\"stop\":"<<hi<<",\"parents\":"<<processed
      <<",\"search_nodes\":"<<calls<<",\"dense_links\":"<<leaves
      <<",\"arc_decisions\":"<<checked<<",\"clique_nodes\":"<<arcCalls<<",\"score_245\":0}\n";
}
