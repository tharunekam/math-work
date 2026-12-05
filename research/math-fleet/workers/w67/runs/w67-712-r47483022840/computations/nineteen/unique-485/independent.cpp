// Independently enumerate the link of the sole 89-degree vertex in a 574-edge
// tetrahedron-free hypergraph. The other vertices all have degree >= 90.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <stdexcept>
using U=uint32_t;
constexpr int N=18;
constexpr U A=(1u<<N)-1;
int pc(U x){return std::popcount(x);}
int pop(U &x){int i=std::countr_zero(x);x=x&(x-1);return i;}
bool bit(U x,int i){return x&(1u<<i);}
struct Family {
  U third[N][N]{};
  int degree[N]{}, pairNeed[N][N]{};
};
struct Search {
  const Family& h;
  std::array<U,N> adj{},can{};
  unsigned long long nodes=0,solutions=0;
  bool aborted=false;
  int comb[N+1][N+1]{};
  explicit Search(const Family& f):h(f){
    for(int i=0;i<N;++i)can[i]=A^(1u<<i);
    for(int i=0;i<=N;++i){comb[i][0]=comb[i][i]=1;for(int j=1;j<i;++j)comb[i][j]=comb[i-1][j]+comb[i-1][j-1];}
  }
  void rec(U todo,int need){
    if(aborted || solutions)return;
    if(++nodes>25000000){aborted=true;return;}
    int deg[N],avail[N],needDegree[N],possible=0,sumLow=0;
    for(int i=0;i<N;++i){
      deg[i]=pc(adj[i]);
      avail[i]=bit(todo,i)?pc(can[i]&todo):0;
      possible+=avail[i];
      needDegree[i]=std::max(0,90-h.degree[i]-deg[i]);
    }
    possible/=2;
    if(need<0||need>possible)return;
    for(int i=0;i<N;++i)for(int j=0;j<i;++j){
      int overlap=bit(adj[i],j);
      // The largest achievable union counts a shared possible edge only once.
      if(bit(todo,i)&&bit(todo,j)&&bit(can[i],j))overlap++;
      int slack=deg[i]+deg[j]+avail[i]+avail[j]-overlap-h.pairNeed[i][j];
      if(slack<0)return;
      // Omitting the potential common edge only loses one from the union; thus
      // the required individual degrees use only the already fixed overlap.
      int floor=h.pairNeed[i][j]+bit(adj[i],j)-deg[i]-deg[j];
      needDegree[i]=std::max(needDegree[i],floor-avail[j]);
      needDegree[j]=std::max(needDegree[j],floor-avail[i]);
    }
    for(int i=0;i<N;++i){
      if(needDegree[i]>avail[i])return;
      sumLow+=needDegree[i];
    }
    if(sumLow>2*need)return;
    if(!todo){if(need==0)++solutions;return;}
    // Choose the largest-numbered vertex on ties; scan neighbour sets upwards.
    int k=-1,low=0,high=0,best=2000000000;
    for(int i=N-1;i>=0;--i)if(bit(todo,i)){
      int l=std::max(needDegree[i],need-(possible-avail[i]));
      int u=std::min({avail[i],need,2*need-sumLow+needDegree[i]});
      if(l>u)return;
      int ways=0;for(int j=l;j<=u;++j)ways+=comb[avail[i]][j];
      if(ways<best){best=ways;k=i;low=l;high=u;}
    }
    const U next=todo^(1u<<k),options=can[k]&next;
    U choose=0;
    do {
      int d=pc(choose);
      if(d>=low&&d<=high){
        auto oldCan=can;
        adj[k]|=choose;
        for(U m=choose;m;){int i=pop(m);adj[i]|=1u<<k;can[i]&=~(choose&h.third[k][i]);}
        rec(next,need-d);
        for(U m=choose;m;){int i=pop(m);adj[i]&=~(1u<<k);}
        adj[k]&=~choose;can=oldCan;
        if(aborted||solutions)return;
      }
      choose=(choose-options)&options;
    }while(choose);
  }
};
int main(int argc,char**argv){
 if(argc!=2)return 2;std::ifstream in(argv[1],std::ios::binary);if(!in)return 3;
 std::array<unsigned char,102> bytes{};int row=0;
 while(in.read(reinterpret_cast<char*>(bytes.data()),bytes.size())){
   Family h;int t=0,m=0;
   for(int i=0;i<N;++i)for(int j=i+1;j<N;++j)for(int k=j+1;k<N;++k,++t)if((bytes[t/8]>>(t%8))&1){
     ++m;++h.degree[i];++h.degree[j];++h.degree[k];
     h.third[i][j]|=1u<<k;h.third[j][i]|=1u<<k;h.third[i][k]|=1u<<j;h.third[k][i]|=1u<<j;h.third[j][k]|=1u<<i;h.third[k][j]|=1u<<i;
   }
   if(m!=485)throw std::runtime_error("wrong parent cardinality");
   for(int i=0;i<N;++i)for(int j=i+1;j<N;++j){
     h.pairNeed[i][j]=h.pairNeed[j][i]=574-405-h.degree[i]-h.degree[j]+pc(h.third[i][j]);
     for(U q=h.third[i][j];q;){int k=pop(q);if(h.third[i][j]&h.third[i][k]&h.third[j][k])throw std::runtime_error("tetrahedron in input");}
   }
   Search s(h);s.rec(A,89);
   std::cout<<row++<<" "<<s.nodes<<" "<<s.solutions<<" "<<s.aborted<<std::endl;
 }
 if(in.gcount()!=0||row!=823)throw std::runtime_error("invalid catalogue length");
}
