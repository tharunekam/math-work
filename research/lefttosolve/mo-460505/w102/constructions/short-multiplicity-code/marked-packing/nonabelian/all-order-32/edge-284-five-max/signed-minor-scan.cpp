#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <vector>
using namespace std;

struct Row { unsigned used,one; };
struct Basis {
 int parent[27];
 Basis(){iota(parent,parent+27,0);}
 int root(int x){return parent[x]==x?x:parent[x]=root(parent[x]);}
 bool join(int x,int y){x=root(x);y=root(y);parent[x]=y;return x!=y;}
};

static inline void add(unsigned& a,unsigned& b,unsigned c,unsigned d){
 unsigned resultA=(a&~(c|d))|(c&~(a|b))|(b&d);
 unsigned resultB=(b&~(c|d))|(d&~(a|b))|(a&c);
 a=resultA;b=resultB;
}
int gram_rank(const array<Row,10>& rows,int n){
 unsigned a[10]={},b[10]={};
 for(int i=0;i<n;i++){
  a[i]|=1u<<i;
  for(int j=0;j<i;j++){
   unsigned common=rows[i].used&rows[j].used;
   if(!common)continue;
   bool opposite=common&(rows[i].one^rows[j].one);
   if(opposite){b[i]|=1u<<j;b[j]|=1u<<i;}
   else{a[i]|=1u<<j;a[j]|=1u<<i;}
  }
 }
 int r=0;
 for(int j=0;j<n;j++){
  const unsigned bit=1u<<j;
  int h=r;while(h<n&&!((a[h]|b[h])&bit))h++;
  if(h==n)continue;
  swap(a[h],a[r]);swap(b[h],b[r]);
  if(b[r]&bit)swap(a[r],b[r]);
  for(int i=r+1;i<n;i++){
   if(a[i]&bit)add(a[i],b[i],b[r],a[r]);
   else if(b[i]&bit)add(a[i],b[i],a[r],b[r]);
  }
  r++;
 }
 return r;
}
int main(int argc,char**argv){
 if(argc!=2)return 2;
 ifstream f(argv[1]);ofstream keep("five-max-284-signed-core.tsv");int n,shape=0;
 while(f>>n){
  array<Row,10>rows{};Basis graph;vector<pair<int,unsigned>>spin;
  for(int i=0;i<n;i++)for(int j=0;j<4;j++){
   int v;f>>v;unsigned mask=1u<<v;
   rows[i].used|=mask;rows[i].one|=mask;
   if(!graph.join(17+i,v))spin.emplace_back(i,mask);
  }
  array<uint64_t,11>count{};
  uint64_t G=1u<<spin.size();
  for(uint64_t word=0;word<G;word++){
   if(word){auto [i,b]=spin[__builtin_ctzll(word)];rows[i].one^=b;}
   int rk=gram_rank(rows,n);
   ++count[rk];
   if(rk<=5){keep<<shape<<" "<<rk<<" "<<word;
    for(int j=0;j<n;j++)keep<<" "<<rows[j].one;
    keep<<"\n";}
  }
  cout<<shape++<<" "<<n<<" "<<spin.size();
  for(auto v:count)cout<<" "<<v;
  cout<<"\n";
 }
}
