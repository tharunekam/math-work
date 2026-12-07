#include <map>
#include <numeric>
#include <tuple>
#include <limits>
class StarSearch {
 using Bits=vector<uint64_t>;
 const array<int,20>& core;const array<array<int,4>,10>& doubles;int pivot;
 vector<Quad> candidates;vector<array<int,9>> occupied;vector<vector<int>> sharePairs;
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
 bool mutualStar(int left,int right)const{
  for(int x:occupied[left])if((contains[x][right>>6]>>(right&63))&1)return false;
  for(int x:candidates[left].m)if(!fixed[x]&&((new_mark[x][right>>6]>>(right&63))&1))return false;
  for(int x:candidates[right].m)if(!fixed[x]&&((new_mark[x][left>>6]>>(left&63))&1))return false;
  return true;
 }
 bool locallyConsistent(int u,const Bits& forbidden,int coverMask,bool& any)const{
  // Retain up to four witnesses for each small domain. Large domains are relaxed.
  array<array<int,4>,5> choices{};array<int,5> counts{};
  bool missing=false;any=false;
  for(int h=0;h<5;h++){
   if(coverMask>>h&1){counts[h]=5;continue;}
   for(int k=firstWord[h];k<=lastWord[h]&&counts[h]<5;k++){
    uint64_t bits=slot[h][u][k]&~forbidden[k];
    while(bits&&counts[h]<5){if(counts[h]<4)choices[h][counts[h]]=64*k+__builtin_ctzll(bits);++counts[h];bits&=bits-1;}
   }
   any|=counts[h]!=0;missing|=counts[h]==0;
   if(missing&&any)return false;
  }
  if(missing)return false;
  for(int h=0;h<5;h++)if(counts[h]<5)for(int k=0;k<h;k++)if(counts[k]<5){
   bool compatible=false;
   for(int i=0;i<counts[h]&&!compatible;i++)for(int j=0;j<counts[k]&&!compatible;j++)
    compatible=mutualStar(choices[h][i],choices[k][j]);
   if(!compatible)return false;
  }
  return true;
 }
 uint64_t limit;
 void unite(Bits& to,const Bits& from){for(int i=0;i<width;i++)to[i]|=from[i];}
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
  for(int u:cand.m){
   auto it=find(active.begin(),active.end(),u);
   if(it==active.end()){
    if(active.size()==32){++terminal;return;} // fifteen known nonmaxima and seventeen future rays
    unite(forbidden,new_mark[u]);
    for(int v:active)for(int t:sec(u,v))unite(forbidden,point[t]);
    merge(used,mateOrd[u]);active.push_back(u);cover.push_back(1<<h);
   }else cover[it-active.begin()]|=1<<h;
  }
  if(!pivotPossible(used,active)){++terminal;return;}
  selection.push_back(q);
  if(depth==40){witness=selection;selection.pop_back();return;}
  if(filled[h]==8){for(int i=0;i<width;i++)forbidden[i]|=color[h][i];}
  // Close potential extra points under the five individually compulsory stars.
  // An unchosen extra with an empty slot cannot appear in any of its remaining quads.
  array<bool,N> selected{};for(int u:active)selected[u]=true;
  for(int round=0;round<5;round++){
   bool changed=false;int possible=0;
   for(int u:optional)if(!selected[u]){
    bool any=false;bool all=locallyConsistent(u,forbidden,0,any);
    if(any&&!all){unite(forbidden,point[u]);changed=true;}
    if(all)possible++;
   }
   if(possible+int(active.size())<32){++terminal;selection.pop_back();return;}
   if(!changed)break;
  }
  for(size_t u=0;u<active.size();u++){bool any=false;if(!locallyConsistent(active[u],forbidden,cover[u],any)){++terminal;selection.pop_back();return;}}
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
  width=(candidates.size()+63)/64;Bits zero(width);point.assign(N,zero);contains.assign(N,zero);nonshort.assign(N,zero);new_mark.assign(N,zero);
  for(auto&b:slot)b.assign(N,zero);for(auto&b:color)b=zero;map<int,vector<int>> shared;
  auto key=[](int a,int b){return min(a,b)*N+max(a,b);};
  for(int j=0;j<(int)candidates.size();j++){const auto& s=candidates[j];int h=s.h;array<int,4>a{core[h],s.m[0],s.m[1],s.m[2]};place(color[h],j);
   for(int v:a){place(contains[v],j);place(point[v],j);if(v!=core[h])place(slot[h][v],j);}
   for(int t=0;t<4;t++)for(int i=0;i<t;i++){shared[key(a[i],a[t])].push_back(j);for(int k:sec(a[i],a[t])){place(contains[k],j);place(nonshort[k],j);}}
  }
  for(int u:optional){auto& ban=new_mark[u];unite(ban,nonshort[u]);for(int n:sec(pivot,u))unite(ban,contains[n]);
   for(int h=0;h<5;h++)for(int n:sec(core[h],u))for(int j=0;j<width;j++)ban[j]|=contains[n][j]&~color[h][j];
   for(int v:optional)if(v!=u&&!pair[u][v])unite(ban,point[v]);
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
  prepareProjection();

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
