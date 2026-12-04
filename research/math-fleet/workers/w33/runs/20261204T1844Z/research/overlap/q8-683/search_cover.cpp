#include <algorithm>
#include <array>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <limits>
#include <random>
#include <string>
#include <vector>

// Fixed-cardinality covering search. A missing edge covers its seven squares.
// We seek 341 missing edges covering all 1792 squares, equivalently a
// 683-edge C4-free subgraph. A nonzero objective is NOT a valid witness.
struct Search {
  static constexpr int NE=1024, NF=1792;
  std::array<std::array<int,4>,NF> faces{};
  std::array<std::array<int,7>,NE> incident{};
  std::array<std::array<int,2>,NE> endpoints{};
  std::array<int,NE> hole{}, cost{}, gain{}, last{};
  std::array<int,NF> count{}, weight{}, badpos{};
  std::array<int,NE> seed{};
  std::vector<int> bad;
  std::mt19937_64 rng;
  long long moves=0;
  int epoch=0, best=NF;
  std::string output;
  std::chrono::steady_clock::time_point start;

  explicit Search(uint64_t s, std::string path): rng(s),output(path) {
    int ids[256][8], seen[NE]={}, ne=0, nf=0;
    for(int x=0;x<256;x++) for(int i=0;i<8;i++) if(!(x&(1<<i))) {
      ids[x][i]=ids[x^(1<<i)][i]=ne;
      endpoints[ne++]={x,x^(1<<i)};
    }
    for(int i=0;i<8;i++) for(int j=i+1;j<8;j++)
      for(int x=0;x<256;x++) if(!(x&((1<<i)|(1<<j)))) {
        faces[nf]={ids[x][i],ids[x][j],ids[x^(1<<i)][j],ids[x^(1<<j)][i]};
        for(int e:faces[nf]) incident[e][seen[e]++]=nf;
        nf++;
      }
    if(ne!=NE||nf!=NF) throw std::runtime_error("cube enumeration");
    for(int e=0;e<NE;e++) if(seen[e]!=7) throw std::runtime_error("edge incidence");
  }
  double elapsed() const {return std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count();}
  void addbad(int f) {badpos[f]=(int)bad.size();bad.push_back(f);}
  void delbad(int f) {int p=badpos[f],g=bad.back();bad[p]=g;badpos[g]=p;bad.pop_back();badpos[f]=-1;}
  void contribution(int f,int sign) {
    if(count[f]==0) for(int e:faces[f]) gain[e]+=sign*weight[f];
    else if(count[f]==1) for(int e:faces[f]) if(hole[e]) cost[e]+=sign*weight[f];
  }
  void flip(int e) {
    for(int f:incident[e]) contribution(f,-1);
    int delta=hole[e]?-1:1;
    hole[e]^=1;
    for(int f:incident[e]) {
      if(count[f]==0) delbad(f);
      count[f]+=delta;
      if(count[f]==0) addbad(f);
      contribution(f,1);
    }
  }
  void resetweights() {
    cost.fill(0);gain.fill(0);weight.fill(1);
    for(int f=0;f<NF;f++) contribution(f,1);
  }
  void initialize(int restart) {
    hole=seed;cost.fill(0);gain.fill(0);last.fill(-1000);weight.fill(1);count.fill(0);badpos.fill(-1);bad.clear();epoch=0;
    for(int f=0;f<NF;f++) {
      for(int e:faces[f]) count[f]+=hole[e];
      if(count[f]==0) addbad(f);
      contribution(f,1);
    }
    std::vector<int> hs;for(int e=0;e<NE;e++)if(hole[e])hs.push_back(e);
    if(hs.size()!=342||!bad.empty()) throw std::runtime_error("seed is not a 682-edge cover");
    if(restart%3==0) {
      int low=100,chosen=-1,ties=0;
      for(int e:hs) {if(cost[e]<low){low=cost[e];chosen=e;ties=1;}else if(cost[e]==low&&rng()%++ties==0)chosen=e;}
      flip(chosen);
    }else flip(hs[rng()%hs.size()]);
    // Some restarts leave the published seed's small neighborhood.
    int perturb=restart%3==2?30:0;
    for(int i=0;i<perturb;i++) {
      int e=rng()%NE;while(hole[e])e=rng()%NE;flip(e);
      int h=rng()%NE;while(!hole[h]||h==e)h=rng()%NE;flip(h);
    }
  }
  void checkpoint(uint64_t randomseed,int restart) {
    int nh=0;for(int x:hole)nh+=x;
    if(nh!=341)throw std::runtime_error("cardinality changed");
    int independentlybad=0;
    for(auto f:faces){int c=0;for(int e:f)c+=hole[e];independentlybad+=(c==0);}
    if(independentlybad!=(int)bad.size())throw std::runtime_error("objective drift");
    std::ofstream out(output);
    out<<"{\n  \"method\": \"fixed-cardinality weighted square-cover local search\",\n  \"n\": 8,\n  \"num_edges\": 683,\n  \"c4_free\": "<<(bad.empty()?"true":"false")<<",\n  \"uncovered_squares\": "<<bad.size()<<",\n  \"random_seed\": "<<randomseed<<",\n  \"restart\": "<<restart<<",\n  \"moves\": "<<moves<<",\n  \"elapsed_seconds\": "<<elapsed()<<",\n  \"edges\": [";
    bool first=true;for(int e=0;e<NE;e++)if(!hole[e]){if(!first)out<<",";first=false;out<<"["<<endpoints[e][0]<<","<<endpoints[e][1]<<"]";}
    out<<"]\n}\n";
  }
  bool run(double seconds,uint64_t randomseed) {
    start=std::chrono::steady_clock::now();int restart=0;double next_report=30;
    while(elapsed()<seconds) {
      initialize(restart);double rs=elapsed(),last_improve=rs;int localbest=NF;
      while(elapsed()<seconds&&elapsed()-rs<45&&elapsed()-last_improve<12) {
        int obj=bad.size();
        if(obj<localbest){localbest=obj;last_improve=elapsed();}
        if(obj<best){best=obj;checkpoint(randomseed,restart);std::cout<<"BEST elapsed="<<elapsed()<<" moves="<<moves<<" restart="<<restart<<" uncovered="<<best<<std::endl;}
        if(obj==0)return true;
        if(elapsed()>next_report){std::cout<<"PROGRESS elapsed="<<elapsed()<<" moves="<<moves<<" restart="<<restart<<" current="<<obj<<" best="<<best<<std::endl;next_report+=30;}
        int f=bad[rng()%bad.size()];int e=-1,g=-1,ties=0;
        if(rng()%100<15)e=faces[f][rng()%4];
        else for(int a:faces[f]){if(gain[a]>g){g=gain[a];e=a;ties=1;}else if(gain[a]==g&&rng()%++ties==0)e=a;}
        flip(e);
        int h=-1,low=std::numeric_limits<int>::max();ties=0;
        for(int a=0;a<NE;a++)if(hole[a]&&a!=e) {
          int v=cost[a]+(epoch-last[a]<7?4:0);
          if(v<low){low=v;h=a;ties=1;}else if(v==low&&rng()%++ties==0)h=a;
        }
        if(h<0)throw std::runtime_error("no removable hole");
        flip(h);last[e]=last[h]=epoch++;moves++;
        if(!bad.empty()&&moves%5==0) {
          for(int b:bad){weight[b]++;for(int a:faces[b])gain[a]++;}
        }
        if(epoch%20000==0)resetweights();
      }
      restart++;
    }
    std::cout<<"END elapsed="<<elapsed()<<" moves="<<moves<<" restarts="<<restart<<" best_uncovered="<<best<<" result=NO_WITNESS_FOUND_NO_NONEXISTENCE_CLAIM"<<std::endl;
    return false;
  }
};
int main(int argc,char**argv) {
  if(argc!=5){std::cerr<<"usage: search_cover SEED_BITS OUTPUT_JSON SECONDS RANDOM_SEED\n";return 2;}
  uint64_t seed=std::stoull(argv[4]);Search search(seed,argv[2]);
  std::ifstream in(argv[1]);std::string bits;in>>bits;
  if(bits.size()!=1024)throw std::runtime_error("seed bit length");
  for(int e=0;e<1024;e++)search.seed[e]=(bits[e]=='0');
  search.run(std::stod(argv[3]),seed);
}
