#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <set>
#include <vector>
#include <cstdlib>
using Row=std::array<unsigned char,85>;
extern "C" int canonical_triples(int,const unsigned char*,unsigned char*,unsigned char*);
static int idx[17][17][17];
struct Tri{int a,b,c;};
int main(){
 std::vector<Tri> triples;
 for(int i=0;i<17;++i)for(int j=i+1;j<17;++j)for(int k=j+1;k<17;++k){idx[i][j][k]=triples.size();triples.push_back({i,j,k});}
 auto has=[](const Row&row,int id){return (row[id>>3]>>(id&7))&1;};
 FILE* o=std::fopen("saturated404.bin","wb");FILE* p=std::fopen("saturated404-maps.bin","wb");
 if(!o||!p)std::abort();
 std::set<Row> seen;
 for(int group=0;group<2;++group){
   FILE* f=std::fopen(group?"repeated.bin":"unique.bin","rb");if(!f)std::abort();
   Row row;unsigned count=0,st=0,ext=0;unsigned long long distribution[18]{};
   for(;;){
     size_t bytes=std::fread(row.data(),1,85,f);if(!bytes)break;if(bytes!=85)std::abort();
     int d[17]{},third[17][17]{},size=0;
     for(int t=0;t<(int)triples.size();++t)if(has(row,t)){auto [i,j,k]=triples[t];++size;++d[i];++d[j];++d[k];third[i][j]|=1<<k;third[i][k]|=1<<j;third[j][k]|=1<<i;}
     if(size!=404||*std::min_element(d,d+17)!=69)std::abort();
     int low=std::count(d,d+17,69);if((group==0)!=(low==1))std::abort();++distribution[low];
     bool saturated=true;
     for(int t=0;t<(int)triples.size();++t){auto [i,j,k]=triples[t];bool completes=third[i][j]&third[i][k]&third[j][k];
       if(has(row,t)&&completes)std::abort();if(!has(row,t)&&!completes)saturated=false;}
     if(saturated){
       Row canon{};unsigned char perm[17];if(canonical_triples(17,row.data(),canon.data(),perm))std::abort();
       unsigned moved=0;for(auto v:perm){if(v>=17)std::abort();moved|=1u<<v;}if(moved!=131071)std::abort();
       for(int t=0;t<(int)triples.size();++t){auto [i,j,k]=triples[t];int v[]={perm[i],perm[j],perm[k]};std::sort(v,v+3);if(has(row,t)!=has(canon,idx[v[0]][v[1]][v[2]]))std::abort();}
       if(!seen.insert(canon).second)std::abort();
       if(group==0&&canon!=row)std::abort();
       if(fwrite(canon.data(),1,85,o)!=85)std::abort();
       unsigned char head[5]={(unsigned char)group,(unsigned char)count,(unsigned char)(count>>8),(unsigned char)(count>>16),(unsigned char)(count>>24)};
       if(fwrite(head,1,5,p)!=5||fwrite(perm,1,17,p)!=17)std::abort();++st;
     }else ++ext;
     ++count;
   }
   if(ferror(f))std::abort();fclose(f);std::printf("group=%d rows=%u saturated=%u extendible=%u",group,count,st,ext);for(int i=1;i<=17;++i)if(distribution[i])std::printf(" degree69[%d]=%llu",i,distribution[i]);std::puts("");std::fflush(stdout);
   if(group==0&&(count!=23427||st!=23427))std::abort();
   if(group==1&&(count!=32468||st!=12114))std::abort();
 }
 if(seen.size()!=35541||fclose(o)||fclose(p))std::abort();return 0;
}
