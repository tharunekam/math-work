// Direct single-exchange closure checker. It scans each of the 89586
// inequivalent extendible systems, all 5486 saturated repeated-optimum systems,
// and every candidate residual representative. No preselected blocker marks
// or stored orbit partition are used.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <vector>
constexpr int N=18,E=816,W=102;
using Bytes=std::array<unsigned char,W>;using Neigh=std::array<std::array<unsigned,18>,18>;
static int id[N][N][N];static std::array<int,3> tri[E];static std::vector<int> effected[E];
static std::map<Bytes,unsigned> catalogue;
extern "C" int canonical_triples(int,const unsigned char*,unsigned char*,unsigned char*);
static void ck(bool b){if(!b)std::abort();}
static bool edge(const Bytes& b,int j){return (b[j/8]>>(j%8))&1;}
static void flip(Bytes& b,Neigh& g,int j){auto [a,c,d]=tri[j];b[j/8]^=1u<<(j%8);g[a][c]^=1u<<d;g[c][a]^=1u<<d;g[a][d]^=1u<<c;g[d][a]^=1u<<c;g[c][d]^=1u<<a;g[d][c]^=1u<<a;}
static unsigned blockers(const Neigh& g,int j){auto [a,b,c]=tri[j];return g[a][b]&g[a][c]&g[b][c];}
static Bytes canonical(const Bytes& b){Bytes k{};std::array<unsigned char,N> p{};ck(!canonical_triples(N,b.data(),k.data(),p.data()));
 unsigned used=0;for(auto v:p){ck(v<N);used|=1u<<v;}ck(__builtin_popcount(used)==N);for(int t=0;t<E;t++){auto[a,c,d]=tri[t];ck(edge(b,t)==edge(k,id[p[a]][p[c]][p[d]]));}return k;}
void check(const char* file,int mode){
 std::ifstream in(file,std::ios::binary);Bytes base{};int sources=0;unsigned long long examined=0,viable=0,residual=0;std::set<unsigned> used;
 while(in.read((char*)base.data(),W)){
  Neigh g{};Bytes tmp{};std::vector<int> plus,unique;std::array<int,N> d{};int sz=0;
  for(int t=0;t<E;t++)if(edge(base,t)){flip(tmp,g,t);++sz;for(auto u:tri[t])++d[u];}
  ck(sz==484&&tmp==base);int min=std::count(d.begin(),d.end(),79);ck(*std::min_element(d.begin(),d.end())>=79);
  for(int t=0;t<E;t++){auto h=blockers(g,t);if(edge(base,t))ck(!h);else if(!h)plus.push_back(t);else if(!(h&(h-1)))unique.push_back(t);}
  ck(mode==0?!plus.empty():plus.empty());if(mode==1)ck(min>=2);if(mode==2)ck(min<=1);
  for(int q:unique){const auto S=tri[q];int v=__builtin_ctz(blockers(g,q));for(int z=0;z<3;z++){examined++;int x=S[z];int m=min-(d[x]==79)-(d[v]==79)+(d[v]==80);if(m>1)continue;ck(d[v]>=80);viable++;int p=id[v][S[(z+1)%3]][S[(z+2)%3]];ck(edge(base,p));
    flip(base,g,p);flip(base,g,q);bool sat=true;
    for(int h:plus)if(!blockers(g,h)){sat=false;break;}
    // Previously blocked triples can acquire zero blockers only by losing p
    // from their completed four-set. Such a triple shares two points with p.
    if(sat)for(int h:effected[p])if(!edge(base,h)&&!blockers(g,h)){sat=false;break;}
    if(sat){for(int t=0;t<E;t++){auto B=blockers(g,t);ck(edge(base,t)?!B:B!=0);}const auto canon=canonical(base);auto hit=catalogue.find(canon);ck(hit!=catalogue.end());used.insert(hit->second);residual++;}
    flip(base,g,q);flip(base,g,p);
  }}
  ++sources;
 }
 ck(in.eof()&&in.gcount()==0);
 std::cout<<"{\"mode\":"<<mode<<",\"sources\":"<<sources<<",\"legal_single_blocker_swaps\":"<<examined<<",\"eligible_residual_swaps\":"<<viable<<",\"saturated_residual_destinations_matched\":"<<residual<<",\"distinct_residual_destinations\":"<<used.size()<<"}"<<std::endl;
}
int main(int argc,char**argv){ck(argc==4);int m=0;for(int a=0;a<N;a++)for(int b=a+1;b<N;b++)for(int c=b+1;c<N;c++){
 std::array<int,3> t{a,b,c};tri[m]=t;do{id[t[0]][t[1]][t[2]]=m;}while(std::next_permutation(t.begin(),t.end()));m++;}
 for(int p=0;p<E;p++){auto t=tri[p];effected[p].push_back(p);for(int x=0;x<N;x++)if(x!=t[0]&&x!=t[1]&&x!=t[2])for(int z=0;z<3;z++)effected[p].push_back(id[t[(z+1)%3]][t[(z+2)%3]][x]);}
 std::ifstream fs(argv[3],std::ios::binary);Bytes b{};unsigned index=0;while(fs.read((char*)b.data(),W)){ck(catalogue.emplace(canonical(b),index++).second);}ck(index==3685);check(argv[1],0);check(argv[2],1);check(argv[3],2);
}
