#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>
using namespace std;
int main(){
 array<vector<int>,8> face;
 for(int x=0;x<(1<<7);x++)face[popcount(unsigned(x))].push_back(x);
 vector<int> old,edges;
 for(int x:face[3])if(x<64)old.push_back(x);
 for(int x:face[2])if(x<64)edges.push_back(x);
 array<uint32_t,15> tested{};
 int counter=0;
 for(int t:face[4])if(t<64){
   for(int i=0;i<20;i++)if((old[i]&t)==old[i])tested[counter]|=1u<<i;
   counter++;
 }
 array<array<array<uint64_t,512>,2>,20> allowed{};
 for(int i=0;i<20;i++){
   unsigned local=0;for(int j=0;j<15;j++)if((old[i]&edges[j])==edges[j])local|=1u<<j;
   for(unsigned link=0;link<32768;link++){
     int m=popcount(link&local);for(int inside=0;inside<=1;inside++)if(m+inside!=1)allowed[i][inside][link/64]|=uint64_t(1)<<(link%64);
   }
 }
 array<uint64_t,35> columns{};
 vector<int> dual=old;for(int e:edges)dual.push_back(e|64);
 for(int i=0;i<35;i++){int tet=127^dual[i];for(int j=0;j<35;j++)if((tet&face[3][j])==face[3][j])columns[i]|=uint64_t(1)<<j;}
 uint64_t valid6=0,nonemptyFull=0,independent=0;
 for(unsigned H=0;H<(1u<<20);H++){
   bool ok=true;for(auto mask:tested)if(popcount(H&mask)==1){ok=false;break;}if(!ok)continue;
   valid6++;
   array<uint64_t,512> pool;pool.fill(~uint64_t(0));
   for(int i=0;i<20;i++)for(int j=0;j<512;j++)pool[j]&=allowed[i][(H>>i)&1][j];
   int k=popcount(H);
   for(unsigned j=0;j<512;j++)for(uint64_t l=pool[j];l;l^=l&-l){
     unsigned link=64*j+countr_zero(l);if(!H&&!link)continue;
     if(k+popcount(link)>20)continue;
     nonemptyFull++;
     uint64_t selection=uint64_t(H)|(uint64_t(link)<<20);array<uint64_t,35> piv{};bool full=true;
     while(selection){int t=countr_zero(selection);selection&=selection-1;auto u=columns[t];while(u){int b=countr_zero(u);if(!piv[b]){piv[b]=u;break;}u^=piv[b];}if(!u){full=false;break;}}
     if(full)independent++;
   }
 }
 cout<<"{\"valid_six_vertex_3_graphs\":"<<valid6<<",\"labeled_nonempty_closed_tetra_families_with_at_most_twenty\":"<<nonemptyFull<<",\"binary_independent\":"<<independent<<"}\n";
}
