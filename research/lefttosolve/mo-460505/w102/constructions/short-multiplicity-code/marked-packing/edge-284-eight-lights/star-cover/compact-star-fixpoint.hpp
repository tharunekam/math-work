#include <map>
#include <numeric>
#include <tuple>
#include <limits>
class StarSearch {
 using Bits=vector<uint64_t>;
 const array<int,20>& core;const array<array<int,4>,10>& doubles;int pivot;
 vector<Quad> candidates;vector<vector<int>> excludedExtras;vector<array<int,9>> occupied;vector<vector<int>> sharePairs;
 array<bool,N> fixed{};
 array<int,N> originally_seen{};vector<int> optional;
 vector<Bits> contains,point,nonshort,new_mark,block;
 array<vector<Bits>,5> slot;
 int width;

 using Rays=array<uint64_t,6>;
 array<int,N> projected{};Rays initialOrd{};
 vector<Rays> quadOrd;array<Rays,N> mateOrd{};
 vector<vector<array<int,3>>> pencil;
 static void markRay(Rays& s,int v){s[v>>6]|=1ull<<(v&63);}
 static bool hasRay(const Rays& s,int v){return (s[v>>6]>>(v&63))&1;}
 static void merge(Rays& s,const Rays& t){for(int i=0;i<6;i++)s[i]|=t[i];}
 bool pivotPossible(const Rays& occupied,const vector<int>& active)const{
  int count=0;for(auto w:occupied)count+=__builtin_popcountll(w);
  if(count>216)return false;
  for(int x:active){
   const int v=projected[x];if(hasRay(occupied,v))return false;
   bool line=false;
   for(auto& p:pencil[v])if(!hasRay(occupied,p[0])&&!hasRay(occupied,p[1])&&!hasRay(occupied,p[2])){line=true;break;}
   if(!line)return false;
  }
  return true;
 }
 void prepareProjection(){
  array<int,N> least{},rayIndex{};
  vector<int> reps;
  for(int v=0;v<N;v++){
   int a=R[v];least[v]=min(a,min(int(plusR[v][pivot]),int(subR[v][pivot])));
   if(least[v]==v&&v){rayIndex[v]=reps.size();reps.push_back(v);}
  }
  if(reps.size()!=364)throw runtime_error("projective quotient");
  for(int v=0;v<N;v++)projected[v]=rayIndex[least[v]];
  for(auto& b:doubles)for(int a:b)for(int c:b)if(a<c)for(int s:sec(a,c))markRay(initialOrd,projected[s]);
  for(int h=0;h<5;h++)for(int a:core)if(a!=core[h])for(int s:sec(a,core[h]))markRay(initialOrd,projected[s]);
  for(int a:optional)for(int h=0;h<5;h++)for(int s:sec(a,core[h]))markRay(mateOrd[a],projected[s]);
  pencil.resize(364);
  for(int i=0;i<364;i++)for(int j=0;j<364;j++)if(i!=j){
   int a=projected[A[reps[i]][reps[j]]],b=projected[A[reps[i]][minusV[reps[j]]]];
   if(j>a||j>b||hasRay(initialOrd,j)||hasRay(initialOrd,a)||hasRay(initialOrd,b))continue;
   pencil[i].push_back({j,a,b});
  }
  for(auto&s:candidates){array<int,4> p{core[s.h],s.m[0],s.m[1],s.m[2]};Rays v{};
   for(int a:p)for(int b:p)if(a<b)for(int t:sec(a,b))markRay(v,projected[t]);
   quadOrd.push_back(v);
  }
 }

 struct PairDomain {array<int,4> qs{};int n=0;};
 array<int,N> pointIndex{};int countPoints;
 vector<PairDomain> pairLists;
 PairDomain& domain(int h,int u,int v){return pairLists[(h*countPoints+pointIndex[u])*countPoints+pointIndex[v]];}
 struct MateGroup {array<uint64_t,32> edges{};array<vector<uint64_t>,32> triples;};
 static bool canGroup(const MateGroup& G,uint64_t remaining,int available){
  int count=__builtin_popcountll(remaining);
  if(count<=available)return true;
  if(count>3*available)return false;
  int minDegree=50,vertex=-1;uint64_t singles=0;
  for(uint64_t word=remaining;word;word&=word-1){
   const int u=__builtin_ctzll(word),deg=__builtin_popcountll(remaining&G.edges[u]);
   if(deg==0)singles|=1ull<<u;
   if(deg<minDegree){minDegree=deg;vertex=u;}
  }
  if(singles)return canGroup(G,remaining&~singles,available-__builtin_popcountll(singles));
  uint64_t rest=remaining&~(1ull<<vertex);
  for(uint64_t tri:G.triples[vertex])if((tri&remaining)==tri&&canGroup(G,remaining&~tri,available-1))return true;
  for(uint64_t neighbors=G.edges[vertex]&rest;neighbors;neighbors&=neighbors-1){
   int v=__builtin_ctzll(neighbors);
   if(canGroup(G,rest&~(1ull<<v),available-1))return true;
  }
  return canGroup(G,rest,available-1);
 }
 bool mateGrouping(const Bits& forbidden,const vector<int>& active,const vector<int>& cover,const array<int,5>& filled){
  for(int h=0;h<5;h++){
   vector<int> mate;for(size_t i=0;i<active.size();i++)if(!(cover[i]>>h&1))mate.push_back(active[i]);
   int n=mate.size(),avail=8-filled[h];if(n<=avail)continue;if(n>3*avail)return false;
   MateGroup data;
   for(int a=0;a<n;a++)for(int b=0;b<a;b++){
    auto& d=domain(h,mate[b],mate[a]);
    for(int j=0;j<d.n;j++){
     int q=d.qs[j];if((forbidden[q>>6]>>(q&63))&1)continue;
     data.edges[a]|=1ull<<b;data.edges[b]|=1ull<<a;
     for(int c0:candidates[q].m)if(c0!=mate[a]&&c0!=mate[b]){
      auto it=find(mate.begin(),mate.begin()+b,c0);
      if(it!=mate.begin()+b){int x=it-mate.begin();uint64_t bits=(1ull<<x)|(1ull<<a)|(1ull<<b);
       data.triples[a].push_back(bits);data.triples[b].push_back(bits);data.triples[x].push_back(bits);}
     }
    }
   }
   if(!canGroup(data,(1ull<<n)-1,avail))return false;
  }
  return true;
 }
 void prepareGroup(){
  countPoints=0;
  for(int p:core)pointIndex[p]=countPoints++;
  for(int p:optional)pointIndex[p]=countPoints++;
  pairLists.resize(5*countPoints*countPoints);
  for(int q=0;q<(int)candidates.size();q++){const auto& cand=candidates[q];
   for(int x:cand.m)for(int y:cand.m)if(x!=y){auto& d=domain(cand.h,x,y);if(d.n>=4)throw runtime_error("too many fourth points");d.qs[d.n++]=q;}
  }
 }
 uint64_t limit;
 void unite(Bits& to,const Bits& from){if(from.empty())return;for(int i=0;i<width;i++)to[i]|=from[i];}
 void place(Bits& mask,int i){mask[i>>6]|=1ull<<(i&63);}
 static bool pair_allowed(int x,int y,int z,const array<int,20>& C,const array<bool,N>& fixed){
  for(int s:sec(x,y))if(s==z||fixed[s])return false;
  array<array<int,2>,6> left,right;
  left[5]=sec(z,x);right[5]=sec(z,y);
  for(int i=0;i<5;i++){left[i]=sec(C[i],x);right[i]=sec(C[i],y);}
  for(int i=0;i<6;i++)for(int j=0;j<6;j++)if(i!=j)for(int s:left[i])if(s==right[j][0]||s==right[j][1])return false;
  return true;
 }
 void advance(int q,const Bits& previous,vector<int> active,vector<int> cover,array<int,5> filled,int depth,vector<int>& selection,Rays used){
  if(++nodes>limit){timeout=true;return;}
  auto& cand=candidates[q];int h=cand.h;Bits forbidden=previous;for(int v:occupied[q])unite(forbidden,contains[v]);for(int u:cand.m)unite(forbidden,slot[h][u]);for(int j:sharePairs[q])place(forbidden,j);++filled[h];merge(used,quadOrd[q]);
  // Every candidate extra that would invalidate this already selected plane is now impossible.
  for(int x:excludedExtras[q])unite(forbidden,point[x]);
  for(int a:cand.m)for(int b:cand.m)if(a<b)for(int x:sec(a,b))if(find(active.begin(),active.end(),x)!=active.end()){++terminal;return;}
  for(int u:cand.m){
   auto it=find(active.begin(),active.end(),u);
   if(it==active.end()){
    if(active.size()==32){++terminal;return;} // fifteen known nonmaxima and seventeen future rays
    unite(forbidden,new_mark[u]);
    for(int v:active)for(int t:sec(u,v))unite(forbidden,point[t]);
    merge(used,mateOrd[u]);active.push_back(u);cover.push_back(1<<h);
   }else cover[it-active.begin()]|=1<<h;
  }
  if(!mateGrouping(forbidden,active,cover,filled)||!pivotPossible(used,active)){++terminal;return;}
  selection.push_back(q);
  if(depth==40){witness=selection;selection.pop_back();return;}
  if(filled[h]==8){for(int i=0;i<width;i++)forbidden[i]|=color[h][i];}
  int nbest=std::numeric_limits<int>::max();const Bits* best=nullptr;
  for(size_t j=0;j<active.size();j++)for(int i=0;i<5;i++)if(!(cover[j]&(1<<i))){
   const Bits& set=slot[i][active[j]];int total=0;
   for(int k=firstWord[i];k<=lastWord[i];k++){total+=__builtin_popcountll(set[k]&~forbidden[k]);if(total>=nbest)break;}
   if(!total){++terminal;selection.pop_back();return;}
   if(total<nbest){nbest=total;best=&set;}
  }
  if(best==nullptr)for(int i=0;i<5;i++)if(filled[i]<8){best=&color[i];break;}
  if(!best){throw runtime_error("cover arithmetic");}
  for(int k=0;k<width&&witness.empty()&&!timeout;k++){
   uint64_t v=(*best)[k]&~forbidden[k];while(v&&witness.empty()&&!timeout){int b=__builtin_ctzll(v);v&=v-1;advance(64*k+b,forbidden,active,cover,filled,depth+1,selection,used);}
  }
  selection.pop_back();
 }
 array<Bits,5> color;array<int,5> firstWord{},lastWord{};
public:
 uint64_t nodes=0,terminal=0;bool timeout=false;vector<int>witness;
 StarSearch(const array<int,20>&c,const array<array<int,4>,10>&b,int p,const vector<Quad>&raw,const vector<int>& extra,uint64_t budget):core(c),doubles(b),pivot(p),optional(extra),limit(budget){
  for(int v:core)fixed[v]=true;
  static uint8_t pair[N][N];for(int u:optional)for(int v:optional)if(u<v)pair[u][v]=pair[v][u]=pair_allowed(u,v,pivot,core,fixed);
  for(const auto&s:raw){bool ok=true;for(int i=0;i<3;i++)for(int j=0;j<i;j++)if(!fixed[s.m[i]]&&!fixed[s.m[j]]&&!pair[s.m[i]][s.m[j]])ok=false;
   if(ok)candidates.push_back(s);}
  width=(candidates.size()+63)/64;Bits zero(width);point.resize(N);contains.resize(N);nonshort.resize(N);new_mark.resize(N);
  for(int v=0;v<N;v++)if(R[v]==v){contains[v]=zero;nonshort[v]=zero;}
  for(int v:core)point[v]=zero;
  for(int v:optional){point[v]=zero;new_mark[v]=zero;}
  for(auto& s:slot){s.resize(N);for(int v:core)s[v]=zero;for(int v:optional)s[v]=zero;}
  for(auto& s:color)s=zero;map<int,vector<int>> shared;
  auto key=[](int a,int b){return min(a,b)*N+max(a,b);};
  for(int j=0;j<(int)candidates.size();j++){const auto& s=candidates[j];int h=s.h;array<int,4>a{core[h],s.m[0],s.m[1],s.m[2]};place(color[h],j);
   for(int v:a){place(contains[v],j);place(point[v],j);if(v!=core[h])place(slot[h][v],j);}
   for(int t=0;t<4;t++)for(int i=0;i<t;i++){shared[key(a[i],a[t])].push_back(j);for(int k:sec(a[i],a[t])){place(contains[k],j);place(nonshort[k],j);}}
  }
  for(int u:optional){auto& ban=new_mark[u];unite(ban,nonshort[u]);for(int n:sec(pivot,u))unite(ban,contains[n]);
   for(int h=0;h<5;h++)for(int n:sec(core[h],u))for(int j=0;j<width;j++)ban[j]|=contains[n][j]&~color[h][j];
   for(int v:optional)if(v!=u&&!pair[u][v])unite(ban,point[v]);
  }
  excludedExtras.resize(candidates.size());
  for(int x:optional)for(int j=0;j<width;j++)for(uint64_t bits=new_mark[x][j];bits;bits&=bits-1){
   excludedExtras[64*j+__builtin_ctzll(bits)].push_back(x);
  }
  occupied.resize(candidates.size());sharePairs.resize(candidates.size());
  for(int j=0;j<(int)candidates.size();j++){auto& ban=sharePairs[j];auto&s=candidates[j];array<int,4>a{core[s.h],s.m[0],s.m[1],s.m[2]};vector<int> ordinary;
   for(int t=0;t<4;t++)for(int i=0;i<t;i++){if(i!=0)for(int k:shared[key(a[i],a[t])])ban.push_back(k);for(int k:sec(a[i],a[t]))ordinary.push_back(k);}
   sort(ordinary.begin(),ordinary.end());ordinary.erase(unique(ordinary.begin(),ordinary.end()),ordinary.end());
   if(ordinary.size()!=9)throw runtime_error("not a quadrangle");
   copy(ordinary.begin(),ordinary.end(),occupied[j].begin());
  }
  for(const auto&b:doubles)for(int h=0;h<5;h++)if(find(b.begin(),b.end(),core[h])!=b.end())for(int v:b)originally_seen[v]|=1<<h;
  for(int h=0;h<5;h++){firstWord[h]=width;lastWord[h]=-1;for(int k=0;k<width;k++)if(color[h][k]){firstWord[h]=min(firstWord[h],k);lastWord[h]=max(lastWord[h],k);}}
  prepareProjection();prepareGroup();

 }
 int size(){return candidates.size();}
 int run(ostream& trace,int cid){vector<int> active(core.begin()+5,core.end()),covered;for(int v:active)covered.push_back(originally_seen[v]);
  int best=1<<30,ch=0,cm=0;for(int v:active)for(int h=0;h<5;h++)if(!(originally_seen[v]>>h&1)){
   int deg=0;for(auto x:slot[h][v])deg+=__builtin_popcountll(x);if(deg<best){best=deg;ch=h;cm=v;}}
  Bits zero(width);array<int,5> fill{};vector<int> sel;int tried=0;
  for(int k=0;k<width&&!timeout&&witness.empty();k++){uint64_t s=slot[ch][cm][k];while(s&&!timeout&&witness.empty()){int j=__builtin_ctzll(s);s&=s-1;tried++;advance(64*k+j,zero,active,covered,fill,1,sel,initialOrd);}}
  trace<<cid<<' '<<pivot<<' '<<size()<<' '<<ch<<' '<<cm<<' '<<best<<' '<<tried<<' '<<nodes<<' '<<terminal<<' '<<(timeout?"open":witness.empty()?"excluded":"possible")<<'\n'<<flush;return tried;
 }
};
