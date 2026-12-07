// Read one low-forest shape per line as its identifier, the number of high
// edges, the number of low edges and the endpoint pairs of the low edges.
// The high vertices are numbered 0..3 separately from the low vertices 0..8.
// Every accepted incidence assignment must produce a directly checked colouring.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <vector>

using namespace std;
using Mask = unsigned;
static int pop(Mask m){ return std::popcount(m); }

struct Check {
  array<Mask,9> low{}, masks{};
  array<Mask,4> high{};
  array<int,4> need{};
  array<int,9> order{};
  array<vector<Mask>,9> options;
  vector<array<int,4>> partitions;
  vector<Mask> components;
  Mask noncut=0;
  uint64_t leaves=0, greedy=0, exact=0, counter=0;

  Mask flood(Mask vs) const {
    if(!vs)return 0;
    Mask reached = vs&-vs;
    for(;;){
      Mask ext=reached;
      for(int i=0;i<9;i++) if(reached>>i&1)ext|=low[i];
      ext&=vs;
      if(ext==reached)return ext;
      reached=ext;
    }
  }

  void prepare(){
    for(int j=0;j<4;j++)need[j]=5-pop(high[j]);
    for(int i=0;i<9;i++){
      for(Mask m=0;m<16;m++)if(pop(m)+pop(low[i])==4)options[i].push_back(m);
      order[i]=i;
    }
    stable_sort(order.begin(),order.end(),[&](int a,int b){return options[a].size()<options[b].size();});
    Mask vs=511;
    while(vs){
      Mask c=flood(vs);vs^=c;components.push_back(c);
      for(int i=0;i<9;i++)if(c>>i&1){
        Mask d=c^(1u<<i);
        if(flood(d)==d)noncut|=1u<<i;
      }
    }
    for(int code=0;code<256;code++){
      int maxcol=-1;
      array<int,4> f{};
      bool ok=true;
      for(int i=0;i<4;i++){
        f[i]=(code>>(2*i))&3;
        if(f[i]>maxcol+1){ok=false;break;}
        maxcol=max(maxcol,f[i]);
        for(int j=0;j<i;j++)if((high[i]>>j&1)&&f[i]==f[j])ok=false;
      }
      if(ok)partitions.push_back(f);
    }
    stable_sort(partitions.begin(),partitions.end(),[](auto a,auto b){return *max_element(a.begin(),a.end())<*max_element(b.begin(),b.end());});
  }

  // A pair of adjacent low vertices forms a four-clique with any high edge
  // contained in their common high neighbourhood.
  bool k4(Mask m) const {
    for(int i=0;i<4;i++)if((m>>i&1)&&(high[i]&m))return true;
    return false;
  }

  bool choose(Mask left,array<Mask,9>& avail,array<int,9>& witness) const{
    if(!left)return true;
    int picked=-1, best=5;
    for(int i=0;i<9;i++)if(left>>i&1){
      int n=pop(avail[i]);if(n==0)return false;
      if(n<best){best=n;picked=i;}
    }
    Mask options=avail[picked];
    while(options){
      Mask c=options&-options;options^=c;
      array<Mask,9> next=avail;
      for(int j=0;j<9;j++)if(low[picked]>>j&1)next[j]&=~c;
      witness[picked]=countr_zero(c);
      if(choose(left^(1u<<picked),next,witness))return true;
    }
    return false;
  }

  bool witness_valid(const array<int,4>& f, array<Mask,9> avail) const{
    array<int,9> witness{};
    if(!choose(511,avail,witness))return false;
    for(int i=0;i<4;i++)for(int j=0;j<i;j++)if((high[i]>>j&1)&&f[i]==f[j])return false;
    for(int i=0;i<9;i++){
      for(int j=0;j<4;j++)if((masks[i]>>j&1)&&witness[i]==f[j])return false;
      for(int j=0;j<i;j++)if((low[i]>>j&1)&&witness[i]==witness[j])return false;
    }
    return true;
  }

  // Return 1 for a greedy list extension with a checked witness, 2 when only
  // the fallback search succeeds, and 0 for a failed colouring.
  int colorable() const{
    for(const auto& f:partitions){
      array<Mask,16> used{};
      for(int m=1;m<16;m++)used[m]=used[m&(m-1)]|(1u<<f[countr_zero((unsigned)m)]);
      array<Mask,9> avail{};
      for(int i=0;i<9;i++)avail[i]=15^used[masks[i]];
      bool all=true;
      for(Mask comp:components){
        bool surplus=false;
        for(int i=0;i<9&&!surplus;i++)if(comp>>i&1){
          if(pop(avail[i])>pop(low[i])){surplus=true;break;}
          if(!(noncut>>i&1))continue;
          for(int j=0;j<9;j++)if((low[i]>>j&1)&&(avail[i]&~avail[j])){surplus=true;break;}
        }
        if(!surplus){all=false;break;}
      }
      if(all){ if(!witness_valid(f,avail))return 0; return 1; }
    }
    for(const auto& f:partitions){
      array<Mask,9> avail{};
      for(int i=0;i<9;i++){
        avail[i]=15;
        for(int j=0;j<4;j++)if(masks[i]>>j&1)avail[i]&=~(1u<<f[j]);
      }
      if(witness_valid(f,avail))return 2;
    }
    return 0;
  }

  // Each low vertex has total degree four. Try each high-neighbour mask of
  // the required cardinality and prune only forced degree or four-clique failures.
  void extend(int k, Mask assigned){
    if(k==9){
      for(auto x:need)if(x!=0)return;
      leaves++;
      int c=colorable();
      if(c==1)greedy++; else if(c==2)exact++; else counter++;
      return;
    }
    int v=order[k];
    for(Mask m:options[v]){
      bool ok=true;
      for(int j=0;j<4;j++){
        int remaining=need[j]-(int)((m>>j)&1);
        if(remaining<0||remaining>8-k){ok=false;break;}
      }
      if(!ok)continue;
      Mask nbs=low[v]&assigned;
      for(int a=0;a<9&&ok;a++)if(nbs>>a&1){
        Mask h=m&masks[a];
        if(k4(h)){ok=false;break;}
        for(int b=a+1;b<9;b++)if((nbs>>b&1)&&(low[a]>>b&1)&&(h&masks[b])){ok=false;break;}
      }
      if(!ok)continue;
      masks[v]=m;
      for(int j=0;j<4;j++)need[j]-=(m>>j)&1;
      extend(k+1,assigned|(1u<<v));
      for(int j=0;j<4;j++)need[j]+=(m>>j)&1;
    }
  }
};

int main(){
  ios::sync_with_stdio(false);
  int id,he,nedge;
  while(cin>>id>>he>>nedge){
    Check initial;
    for(int i=0;i<nedge;i++){
      int a,b;cin>>a>>b;initial.low[a]|=1u<<b;initial.low[b]|=1u<<a;
    }
    for(int t=0;t<(he==1?1:2);t++){
      auto C=initial;
      C.high[0]|=2;C.high[1]|=1;
      if(he==2){
        int a=(t==0?0:3),b=2;
        C.high[a]|=1u<<b;C.high[b]|=1u<<a;
      }
      C.prepare();C.extend(0,0);
      cout<<id<<" "<<he<<" "<<t<<" "<<C.leaves<<" "<<C.greedy<<" "<<C.exact<<" "<<C.counter<<endl;
    }
  }
}
