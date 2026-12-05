/* Orbits of the first neighborhood under explicit transpositions of twins
in the base hypergraph fixing the first chosen vertex. Each saved permutation
is verified on all old triples before it is used. It bijectively sends a
canonical neighbor subset to one specified labeled subset, so expansion
counts distinct links exactly once. */
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <vector>
static unsigned nv, pivot, maxmask;
using P=std::array<unsigned char,14>;
static std::vector<std::vector<P>> transporters;
static bool equivalent[14][14], table[14][14][14];
extern "C" void check_map(int id,const char* base,const uint16_t *link);
extern "C" void prepare_root(int n,const char *bits,int u) {
 nv=n; pivot=u; maxmask=1u<<n;transporters.clear();transporters.resize(maxmask);
 std::memset(table,0,sizeof(table));std::memset(equivalent,0,sizeof(equivalent));
 int at=0;for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)for(int k=j+1;k<n;k++,at++)
   if(bits[at]=='1'){table[i][j][k]=table[i][k][j]=table[j][i][k]=table[j][k][i]=table[k][i][j]=table[k][j][i]=true;}
 for(int i=0;i<n;i++)for(int j=i;j<n;j++){
  bool ok=true;for(int a=0;a<n;a++)for(int b=a+1;b<n;b++)
   if(a!=i&&a!=j&&b!=i&&b!=j&&table[i][a][b]!=table[j][a][b])ok=false;
  equivalent[i][j]=equivalent[j][i]=ok;
 }
 std::vector<std::vector<int>> classes;unsigned seen=1u<<u;
 for(int i=0;i<n;i++)if(!(seen&(1u<<i))){
  std::vector<int> c;for(int j=i;j<n;j++)if(!(seen&(1u<<j))&&equivalent[i][j]){c.push_back(j);seen|=1u<<j;}
  classes.push_back(std::move(c));
 }
 for(unsigned s=0;s<maxmask;s++)if(!(s&(1u<<u))){
  unsigned can=0;P p{};p[u]=u;
  for(const auto& c:classes){
   std::vector<int> yes,no;for(int x:c)((s&(1u<<x))?yes:no).push_back(x);
   for(unsigned z=0;z<c.size();z++){
    if(z<yes.size()) {can|=1u<<c[z];p[c[z]]=yes[z];}
    else p[c[z]]=no[z-yes.size()];
   }
  }
  unsigned image=0;for(int i=0;i<n;i++){if(can&(1u<<i))image|=1u<<p[i];
   for(int j=i+1;j<n;j++)for(int k=j+1;k<n;k++)if(table[i][j][k]!=table[p[i]][p[j]][p[k]])std::abort();}
  if(image!=s||p[u]!=u)std::abort();transporters[can].push_back(p);
 }
}
extern "C" int root_representative(unsigned opts){return !transporters[opts].empty();}
extern "C" uint64_t expanded(int seed,const char* base,const uint16_t* link){
 const auto& ms=transporters[link[pivot]];
 if(ms.empty())std::abort();
 for(const P&p:ms){
  uint16_t out[14]={0};
  for(unsigned i=0;i<nv;i++)for(unsigned j=i+1;j<nv;j++)if(link[i]&(1u<<j)){
   out[p[i]]|=1u<<p[j];out[p[j]]|=1u<<p[i];
  }
  check_map(seed,base,out);
 }
 return ms.size();
}
