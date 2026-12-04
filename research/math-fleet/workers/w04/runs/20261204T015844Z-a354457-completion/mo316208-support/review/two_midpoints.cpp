// Reconstruct every open path that uses two specified high midpoint sums.
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <numeric>
#include <random>
#include <vector>
using Edge=std::pair<int,int>;
constexpr std::array<int64_t,10> primes={1000000007,999999937,999999929,999999893,999999883,999999797,999999761,999999757,999999751,999999739};
struct Tile{int id;std::vector<Edge> e;};
struct Path{bool ok=false;std::vector<Edge> edges;};
struct Solver{std::array<char,192> O{},I{},L{},R{},used{};std::vector<Tile> tiles;std::vector<int> fixed,starts;
 std::array<std::array<int64_t,192>,10> wt;std::array<std::array<Path,2>,30> path;std::vector<Edge> add;std::string output;
 long long cases=0,geometry=0;int S=0,T=0,source_label=156,sink_label=160;bool found=false,flex=false;
 void choices(int idx,int skipped){
  if(idx==(int)starts.size()){
   if(flex&&skipped<0)return;
   geometry++;for(int z=0;z<10;z++){int64_t sums[2]={};for(auto[a,b]:add){int d=b-a;sums[a+b!=S]+=(d<0?-1:1)*wt[z][std::abs(d)];}if(sums[0]%primes[z]||sums[1]%primes[z])return;}
   std::vector<int> pool;for(int u=0;u<192;u++)if(L[u]&&R[u]&&!used[u])pool.push_back(u);if(pool.size()%2)return;
   int source=source_label,sink=sink_label;if(flex){sink=skipped;for(int u=0;u<192;u++)if(R[u]&&!L[u]&&!used[u])source=u;}
   std::ofstream f(output);f<<"{\"source\":"<<source<<",\"sink\":"<<sink<<",\"fixed_ids\":[";for(int j=0;j<int(fixed.size());j++)f<<(j?",":"")<<tiles[fixed[j]].id;
   f<<"],\"add\":[";for(int i=0;i<(int)add.size();i++)f<<(i?",":"")<<'['<<add[i].first<<','<<add[i].second<<']';
   f<<"],\"pool\":[";for(int i=0;i<(int)pool.size();i++)f<<(i?",":"")<<pool[i];f<<"],\"S\":"<<S<<",\"T\":"<<T<<"}\n";found=true;return;
  }
  if(flex&&skipped<0){choices(idx+1,starts[idx]);if(found)return;}
  for(auto& p:path[idx]){if(!p.ok)continue;bool conflict=false;for(auto[a,b]:p.edges)conflict|=used[b];if(conflict)continue;
   for(auto e:p.edges){add.push_back(e);used[e.second]=true;}choices(idx+1,skipped);if(found)return;
   for(auto e:p.edges){add.pop_back();used[e.second]=false;}
  }
 }
 void test(){
  cases++;L=O;R=I;for(auto i:fixed)for(auto[a,b]:tiles[i].e){L[a]=false;R[b]=false;}
  starts.clear();for(int u=0;u<192;u++)if(L[u]&&!R[u])starts.push_back(u);
  if(starts.empty()||starts.size()>path.size())return;
  int maxsum=2*160-1;
  for(S=1;S<=maxsum;S++)for(T=S+1;T<=maxsum;T++){
   int misses=0;
   for(int i=0;i<(int)starts.size();i++){
    bool ok=false;for(int first=0;first<2;first++){
     auto&p=path[i][first];p.ok=false;p.edges.clear();int v=starts[i],q=first;
     for(int k=0;k<384;k++,q^=1){int w=(q?T:S)-v;if(w<0||w>=192||w==v||!R[w])break;
      p.edges.emplace_back(v,w);if(!L[w]){p.ok=true;ok=true;break;}v=w;
     }
    }if(!ok&&++misses>int(flex))break;
   }
   if(misses<=int(flex)){choices(0,-1);if(found)return;}
  }
 }
};
int main(int argc,char**argv){if(argc<4||argc>6)return 2;Solver h;h.flex=argc==5;if(argc==6){h.source_label=atoi(argv[4]);h.sink_label=atoi(argv[5]);}h.output=argv[2];int n;std::cin>>n;for(int i=0,x;i<n;i++){std::cin>>x;h.O[x]=true;}std::cin>>n;for(int i=0,x;i<n;i++){std::cin>>x;h.I[x]=true;}std::cin>>n;
 for(int i=0;i<n;i++){int k,id;std::cin>>id>>k;Tile t{id,{}};for(int j=0,a,b;j<k;j++){std::cin>>a>>b;t.e.emplace_back(a,b);}h.tiles.push_back(t);}
 // The numerator after multiplying by lcm(1,...,191) has at most 283 bits;
 // the product of these ten pairwise-distinct primes has 299 bits.
 for(int z=0;z<10;z++){auto p=primes[z];h.wt[z][1]=1;for(int i=2;i<192;i++)h.wt[z][i]=p-(p/i)*h.wt[z][p%i]%p;}
 std::vector<int> best;std::ifstream in(argv[1]);int id;while(in>>id){auto iter=std::find_if(h.tiles.begin(),h.tiles.end(),[&](auto&t){return t.id==id;});if(iter==h.tiles.end())return 2;best.push_back(iter-h.tiles.begin());}
 std::vector<int> masks={0};for(int i=0;i<(int)best.size();i++)masks.push_back(1<<i);for(int i=0;i<(int)best.size();i++)for(int j=i+1;j<(int)best.size();j++)masks.push_back((1<<i)|(1<<j));
 std::mt19937 rng(76029);auto start=std::chrono::steady_clock::now();int ncase=0;
 while(!h.found&&std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count()<std::atoi(argv[3])){
  int mask=ncase<(int)masks.size()?masks[ncase]:int(rng())&int(rng())&((1<<best.size())-1);ncase++;h.fixed.clear();for(int j=0;j<(int)best.size();j++)if(!(mask>>j&1))h.fixed.push_back(best[j]);h.test();}
 std::cerr<<"neighbor cases "<<h.cases<<" geometries reaching all ports "<<h.geometry<<" witness "<<h.found<<'\n';}
