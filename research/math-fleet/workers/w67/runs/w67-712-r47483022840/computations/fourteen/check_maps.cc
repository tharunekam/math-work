/* Verify the target of every individual labelled positive extension. Every
successful map is explicitly tested on all triples, independently of the
refinement tests used to find it. Only the first matching target is needed. */
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <string>
#include <unordered_map>
#include <vector>
static int nv;
using PairTable=std::array<std::array<unsigned,14>,14>;
using Profile=std::array<std::string,14>;
struct Family {PairTable p{}; Profile sig{}; int ordinal;};
static std::unordered_map<std::string,std::vector<Family>> database;
static FILE* proof;
static void add(PairTable &p,int a,int b,int c){
 p[a][b]|=1u<<c;p[a][c]|=1u<<b;p[b][a]|=1u<<c;
 p[b][c]|=1u<<a;p[c][a]|=1u<<b;p[c][b]|=1u<<a;
}
static std::string profile(Family& h){
 std::array<int,14> d{};for(int i=0;i<nv;i++)for(int j=0;j<nv;j++)d[i]+=__builtin_popcount(h.p[i][j]);
 for(int i=0;i<nv;i++){
  std::vector<unsigned> ns;for(int j=0;j<nv;j++)if(j!=i)ns.push_back(16*(d[j]/2)+__builtin_popcount(h.p[i][j]));
  std::sort(ns.begin(),ns.end());h.sig[i].push_back((char)(d[i]/2));
  for(unsigned k:ns){h.sig[i].push_back(char(k>>8));h.sig[i].push_back(char(k));}
 }
 auto rows=h.sig;std::sort(rows.begin(),rows.begin()+nv);std::string ret;
 for(int i=0;i<nv;i++)ret+=rows[i];return ret;
}
static bool mapping(const Family &a,const Family& b,std::array<int,14>&p){
 std::array<unsigned,14> avail{};
 for(int i=0;i<nv;i++)for(int j=0;j<nv;j++)if(a.sig[i]==b.sig[j])avail[i]|=1u<<j;
 auto rec=[&](auto&&self,unsigned fixed,unsigned used)->bool{
  if(__builtin_popcount(fixed)==nv){
   for(int i=0;i<nv;i++)for(int j=i+1;j<nv;j++)for(int k=j+1;k<nv;k++)
    if(((a.p[i][j]>>k)&1)!=((b.p[p[i]][p[j]]>>p[k])&1))return false;
   return true;
  }
  unsigned best=0;int vertex=-1;
  for(int i=0;i<nv;i++)if(!(fixed&(1u<<i))){
   unsigned opts=avail[i]&~used;
   for(unsigned o=opts;o;o&=o-1){
    int j=__builtin_ctz(o);bool okay=true;
    for(unsigned u=fixed;u&&okay;u&=u-1){
     int x=__builtin_ctz(u);
     if(__builtin_popcount(a.p[i][x])!=__builtin_popcount(b.p[j][p[x]])){okay=false;break;}
     for(unsigned v=u&(u-1);v;v&=v-1){
      int y=__builtin_ctz(v);
      if(((a.p[i][x]>>y)&1)!=((b.p[j][p[x]]>>p[y])&1)){okay=false;break;}
     }
    }
    if(!okay)opts&=~(1u<<j);
   }
   if(!opts)return false;
   if(vertex<0||__builtin_popcount(opts)<__builtin_popcount(best)){best=opts;vertex=i;}
  }
  for(unsigned o=best;o;o&=o-1){int j=__builtin_ctz(o);p[vertex]=j;
   if(self(self,fixed|(1u<<vertex),used|(1u<<j)))return true;}
  return false;
 };
 return rec(rec,0,0);
}
extern "C" void start_maps(int n,const char* childfile,const char* destination){
 nv=n+1;std::ifstream f(childfile);if(!f){std::perror("child cohort");std::exit(21);}
 proof=std::fopen(destination,"w");if(!proof){std::perror("proof");std::exit(22);}
 int idx=0;
 for(std::string line;std::getline(f,line);){
  if(line.empty())continue;
  if(line.size()!=size_t(nv*(nv-1)*(nv-2)/6))std::exit(23);
  Family h{};int pos=0;
  for(int i=0;i<nv;i++)for(int j=i+1;j<nv;j++)for(int k=j+1;k<nv;k++,pos++)
   if(line[pos]=='1')add(h.p,i,j,k);else if(line[pos]!='0')std::exit(24);
  h.ordinal=idx++;auto key=profile(h);database[key].push_back(std::move(h));
 }
}
extern "C" void check_map(int seed,const char* source,const uint16_t* link){
 const int n=nv-1;
 Family h{};int b=0;
 for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)for(int k=j+1;k<n;k++,b++)if(source[b]=='1')add(h.p,i,j,k);
 std::string linkbits;for(int i=0;i<n;i++)for(int j=i+1;j<n;j++){
  const bool x=(link[i]>>j)&1;linkbits+=x?'1':'0';if(x)add(h.p,i,j,n);
 }
 auto key=profile(h);auto it=database.find(key);
 if(it!=database.end())for(const Family&r:it->second){
  std::array<int,14> p{};
  if(mapping(h,r,p)){
   std::fprintf(proof,"%d %s %d ",seed,linkbits.c_str(),r.ordinal);
   for(int i=0;i<nv;i++)std::fputc("0123456789abcd"[p[i]],proof);
   std::fputc('\n',proof);return;
  }
 }
 std::fprintf(stderr,"unclassified link at raw parent %d -> %s\n",seed,linkbits.c_str());std::exit(25);
}
