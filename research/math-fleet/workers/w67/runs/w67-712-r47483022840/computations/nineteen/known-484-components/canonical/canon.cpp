// Canonical form of a finite uniform triple system (at most 19 vertices).
// Refine using invariant vertex-color / pair-codegree histograms. Remaining
// color cells are individualized exhaustively, except exact twin swaps.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstring>
#include <vector>
using byte=unsigned char;
constexpr int MAXN=19,MAXBITS=969,MAXBYTES=(MAXBITS+7)/8;
using Perm=std::array<byte,MAXN>;
using Mask=std::array<byte,MAXBYTES>;
struct Canon {
 int n,nt,sz,idx[MAXN][MAXN][MAXN]{};
 std::uint32_t third[MAXN][MAXN]{};
 int co[MAXN][MAXN]{},degree[MAXN]{};
 bool twins[MAXN][MAXN]{};
 struct Edge {int a,b,c;};
 std::vector<Edge> edges;
 bool has=false;
 Mask best{};Perm pi{};
 Canon(int order,const byte *raw):n(order) {
   nt=0;
   for(int i=0;i<n;++i)for(int j=i+1;j<n;++j)for(int k=j+1;k<n;++k){
     idx[i][j][k]=idx[i][k][j]=idx[j][i][k]=idx[j][k][i]=idx[k][i][j]=idx[k][j][i]=nt;
     if((raw[nt/8]>>(nt%8))&1){
       edges.push_back({i,j,k});++degree[i];++degree[j];++degree[k];
       third[i][j]|=1u<<k;third[j][i]|=1u<<k;third[i][k]|=1u<<j;
       third[k][i]|=1u<<j;third[j][k]|=1u<<i;third[k][j]|=1u<<i;
     }
     ++nt;
   }
   sz=(nt+7)/8;
   for(int i=0;i<n;++i)for(int j=0;j<n;++j)co[i][j]=__builtin_popcount(third[i][j]);
   for(int i=0;i<n;++i)for(int j=i+1;j<n;++j){
     bool same=true;
     unsigned domain=((1u<<n)-1)^(1u<<i)^(1u<<j);
     for(int k=0;k<n;++k)if(k!=i&&k!=j&&((third[i][k]^third[j][k])&domain)){same=false;break;}
     twins[i][j]=twins[j][i]=same;
   }
 }
 int triple_refine(Perm &color,int cells){
   std::array<std::array<unsigned short,MAXN*MAXN+1>,MAXN> sig{};
   std::array<int,MAXN> order{};
   auto pair_slot=[](int x,int y){if(x>y)std::swap(x,y);return 1+MAXN*x+y;};
   for(int i=0;i<n;++i){sig[i][0]=color[i];order[i]=i;}
   for(auto e:edges){
     ++sig[e.a][pair_slot(color[e.b],color[e.c])];++sig[e.b][pair_slot(color[e.a],color[e.c])];++sig[e.c][pair_slot(color[e.a],color[e.b])];
   }
   std::sort(order.begin(),order.begin()+n,[&](int a,int b){return sig[a]<sig[b];});
   int k=0;for(int z=0;z<n;++z){if(z&&sig[order[z]]!=sig[order[z-1]])++k;color[order[z]]=static_cast<byte>(k);}
   return k+1;
 }
 int refine(Perm &color){
   // At most 18 pairs (colour of other vertex, original pair codegree).
   // Sorting them lexicographically is equivalent to a canonical histogram.
   for(;;){
     int oldcolors=0;for(int i=0;i<n;++i)oldcolors=std::max(oldcolors,1+int(color[i]));
     std::array<std::array<unsigned short,MAXN>,MAXN> sig{};
     std::array<int,MAXN> order{};
     for(int i=0;i<n;++i){
        order[i]=i;sig[i][0]=color[i];int z=1;
        for(int j=0;j<n;++j)if(i!=j)sig[i][z++]=static_cast<unsigned short>(MAXN*color[j]+co[i][j]);
        std::sort(sig[i].begin()+1,sig[i].begin()+n);
     }
     std::sort(order.begin(),order.begin()+n,[&](int a,int b){return sig[a]<sig[b];});
     int c=0;
     for(int x=0;x<n;++x){
       if(x>0&&sig[order[x]]!=sig[order[x-1]])++c;
       color[order[x]]=static_cast<byte>(c);
     }
     if(c+1==n)return n;
     if(c+1==oldcolors){int t=triple_refine(color,c+1);if(t==c+1||t==n)return t;}
   }
 }
 void search(Perm color){
   int cells=refine(color);
   if(cells==n){
     Mask candidate{};
     for(auto e:edges){int j=idx[color[e.a]][color[e.b]][color[e.c]];candidate[j/8]|=byte(1u<<(j%8));}
     if(!has||std::lexicographical_compare(candidate.begin(),candidate.begin()+sz,best.begin(),best.begin()+sz)){
       best=candidate;pi=color;has=true;
     }
     return;
   }
   int sizes[MAXN]{};for(int i=0;i<n;++i)++sizes[color[i]];
   int cell=-1;for(int k=0;k<cells;++k)if(sizes[k]>1&&(cell<0||sizes[k]<sizes[cell]))cell=k;
   for(int i=0;i<n;++i)if(color[i]==cell){
     bool duplicate=false;
     for(int j=0;j<i;++j)if(color[j]==cell&&twins[i][j]){duplicate=true;break;}
     if(duplicate)continue;
     Perm next=color;next[i]=static_cast<byte>(cells);search(next);
   }
 }
 void run(){Perm c{};int deg[MAXN];std::copy(degree,degree+n,deg);std::sort(deg,deg+n);int *end=std::unique(deg,deg+n);
   for(int i=0;i<n;++i)c[i]=static_cast<byte>(std::lower_bound(deg,end,degree[i])-deg);search(c);}
};
extern "C" int canonical_triples(int n,const byte *raw,byte *out,byte *perm){
 if(n<3||n>MAXN)return -1;
 Canon c(n,raw);c.run();std::memcpy(out,c.best.data(),c.sz);std::memcpy(perm,c.pi.data(),n);return 0;
}
