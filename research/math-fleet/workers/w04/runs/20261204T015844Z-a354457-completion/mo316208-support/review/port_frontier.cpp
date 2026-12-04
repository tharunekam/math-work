// Solve the degree-balanced components touching one-sided cap ports.
#include <algorithm>
#include <array>
#include <chrono>
#include <climits>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <random>
#include <vector>
using U=uint64_t;
struct Bits {std::array<U,3> w{};
 bool has(int x)const{return w[x/64]>>(x%64)&1;}
 void add(int x){w[x/64]|=U(1)<<(x%64);}
 bool hit(const Bits&b)const{return (w[0]&b.w[0])||(w[1]&b.w[1])||(w[2]&b.w[2]);}
 int n()const{return __builtin_popcountll(w[0])+__builtin_popcountll(w[1])+__builtin_popcountll(w[2]);}
 Bits operator^(const Bits&b)const{return {{w[0]^b.w[0],w[1]^b.w[1],w[2]^b.w[2]}};}
};
struct Tile {int id,k;Bits a,b,delta;};
struct Context {
 std::vector<Tile> tile;std::vector<int> through[2][192];Bits supply,demand;
 std::vector<int> cur,anchor;std::mt19937 gen;int best=INT_MAX,depth=0,slack=0,branch=0;
 long long nodes=0,limit=0;bool solved=false;std::string out;
 void save(int gaps,const Bits& usedA,const Bits&usedB){
  std::ofstream f(out);f<<"{\"one_sided_defects\":"<<gaps<<",\"nodes\":"<<nodes<<",\"row_ids\":[";
  for(int i=0;i<(int)cur.size();i++)f<<(i?",":"")<<tile[cur[i]].id;
  f<<"],\"unpaired_pool\":[";bool first=true;
  for(int j=0;j<192;j++)if(supply.has(j)&&demand.has(j)&&!usedA.has(j)&&!usedB.has(j)){f<<(first?"":",")<<j;first=false;}
  f<<"]}\n";std::cerr<<"defects "<<gaps<<" rows "<<cur.size()<<" nodes "<<nodes<<'\n';
 }
 void visit(Bits a,Bits b,Bits active){
  int defects=active.n();if(++nodes>=limit||solved)return;
  int pool=0;if(defects<=best){for(int j=0;j<192;j++)pool+=supply.has(j)&&demand.has(j)&&!a.has(j)&&!b.has(j);}
  if(defects<best&&pool%2==0){best=defects;save(defects,a,b);if(!defects){solved=true;return;}anchor=cur;}
  if((int)cur.size()>=depth||defects>slack||!defects)return;
  int low=INT_MAX;std::vector<int> options;
  for(int z=0;z<3;z++){U mask=active.w[z];while(mask){int h=__builtin_ctzll(mask)+64*z;mask&=mask-1;
   int dir=(supply.has(h)&&!a.has(h))?0:1;std::vector<int> cand;
   for(int i:through[dir][h]){auto& t=tile[i];if(!a.hit(t.a)&&!b.hit(t.b))cand.push_back(i);if((int)cand.size()>low)break;}
   if(cand.empty())return;if((int)cand.size()<low){low=cand.size();options.swap(cand);}
  }}
  std::vector<std::pair<int,int>> queue;for(int i:options){auto&t=tile[i];int after=(active^t.delta).n();if(after<=slack)queue.emplace_back(70*after+int(gen()%260),i);}
  int k=std::min(branch,(int)queue.size());std::partial_sort(queue.begin(),queue.begin()+k,queue.end());
  for(int j=0;j<k;j++){auto i=queue[j].second;auto&t=tile[i];cur.push_back(i);visit(a^t.a,b^t.b,active^t.delta);cur.pop_back();if(solved||nodes>=limit)return;}
 }
};
int main(int argc,char**argv){if(argc!=4&&argc!=5)return 2;Context h;h.gen.seed(atoi(argv[1]));h.out=argv[3];int secs=atoi(argv[2]);
 int n,k;std::cin>>n;for(int j=0,x;j<n;j++){std::cin>>x;h.supply.add(x);}std::cin>>n;for(int j=0,x;j<n;j++){std::cin>>x;h.demand.add(x);}std::cin>>n;
 for(int i=0;i<n;i++){Tile t{};std::cin>>t.id>>t.k;for(int j=0;j<t.k;j++){int a,b;std::cin>>a>>b;t.a.add(a);t.b.add(b);h.through[0][a].push_back(i);h.through[1][b].push_back(i);}t.delta=t.a^t.b;h.tile.push_back(t);}
 if(argc==5){std::ifstream file(argv[4]);int id;while(file>>id){auto e=std::find_if(h.tile.begin(),h.tile.end(),[&](auto&t){return t.id==id;});if(e==h.tile.end())return 2;h.anchor.push_back(e-h.tile.begin());}}
 auto start=std::chrono::steady_clock::now();int restarts=0;
 while(!h.solved&&std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count()<secs){
  Bits a{},b{},active=h.supply^h.demand;h.cur.clear();if(argc==5&&(restarts==0||h.gen()%10)){
   auto initial=h.anchor;int pct=restarts==0?100:25+h.gen()%70;for(int i:initial)if(int(h.gen()%100)<pct){h.cur.push_back(i);a=a^h.tile[i].a;b=b^h.tile[i].b;active=active^h.tile[i].delta;}}
  h.depth=h.cur.size()+8+h.gen()%18;h.slack=std::max(active.n()+2,10+2*int(h.gen()%10));h.branch=2+h.gen()%7;h.limit=h.nodes+1500;h.visit(a,b,active);restarts++;
 }
 std::cerr<<"runs "<<restarts<<" nodes "<<h.nodes<<" best "<<h.best<<'\n';}
