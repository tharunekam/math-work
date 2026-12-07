#include <map>
#include <numeric>
#include <tuple>
#include <limits>
class StarSearch {
 using Bits=vector<uint64_t>;
 const array<int,20>& core;const array<array<int,4>,10>& doubles;int pivot;
 vector<Quad> candidates;
 array<bool,N> fixed{};
 array<int,N> originally_seen{};vector<int> optional;
 vector<Bits> contains,point,nonshort,new_mark,block;
 array<vector<Bits>,5> slot;
 int width;
 struct Host {int h;array<int,13> rays;Bits banned;};
 vector<array<int,9>> occupied;vector<vector<int>> sharePairs;vector<Host> hosts;
 vector<Bits> cuts,colliding;
 array<Bits,20> hostGroups;
 vector<int> lowword,highword;
 void computePivotDomains(){
  array<bool,N> dead{};for(auto& B:doubles)for(int a:B)for(int b:B)if(a<b)for(int t:sec(a,b))dead[t]=true;
  for(int i=0;i<5;i++)for(int p:core)if(p!=core[i])for(int t:sec(core[i],p))dead[t]=true;
  for(int h=0;h<20;h++){
   array<bool,N> seen{};const int a=core[h];vector<int> line{0,pivot,minusV[pivot],a,minusV[a],A[pivot][a],A[minusV[pivot]][a],A[pivot][minusV[a]],A[minusV[pivot]][minusV[a]]};
   for(int u:line)seen[R[u]]=true;
   for(int u=1;u<N;u++)if(u==R[u]&&!seen[u]){
    array<int,13> P{};int n=0;
    for(int k:line)if(k==R[k]&&k)P[n++]=k;
    for(int k:line){int v=R[A[u][k]];seen[v]=true;P[n++]=v;}
    if(n!=13)throw runtime_error("host size");
    bool ok=true;int occupied=0;
    for(int v:P){if(dead[v]||(h<5&&fixed[v]&&v!=a))ok=false;if(fixed[v])occupied++;}
    if(!ok||occupied>3)continue;
    Bits ban(width);array<bool,N> privateRay{};
    for(int v:P)if(v!=pivot){if(h<5&&v!=a)unite(ban,contains[v]);else unite(ban,nonshort[v]);privateRay[v]=true;}
    for(int v:optional){bool prohibited=privateRay[v]&&(h<5||occupied==3);for(int i=0;i<5;i++)for(int t:sec(core[i],v))if(privateRay[t])prohibited=true;if(prohibited)unite(ban,point[v]);}
    hosts.push_back({h,P,std::move(ban)});
   }
  }
  int words=(hosts.size()+63)/64;for(auto& b:hostGroups)b=Bits(words);
  cuts.assign(candidates.size(),Bits(words));colliding.assign(hosts.size(),Bits(words));
  for(int i=0;i<(int)hosts.size();i++){
   place(hostGroups[hosts[i].h],i);
   for(int k=0;k<width;k++){uint64_t v=hosts[i].banned[k];while(v){int j=__builtin_ctzll(v);v&=v-1;place(cuts[64*k+j],i);}}
   for(int j=0;j<(int)hosts.size();j++)if(i!=j){bool collide=hosts[i].h==hosts[j].h;
    for(int u:hosts[i].rays)if(u!=pivot&&find(hosts[j].rays.begin(),hosts[j].rays.end(),u)!=hosts[j].rays.end())collide=true;
    if(hosts[i].h!=hosts[j].h&&find(hosts[j].rays.begin(),hosts[j].rays.end(),hosts[i].rays[0])!=hosts[j].rays.end()){
     bool identical=true;for(int u:hosts[i].rays)if(find(hosts[j].rays.begin(),hosts[j].rays.end(),u)==hosts[j].rays.end())identical=false;
     if(identical)collide=false;
    }
    if(collide)place(colliding[i],j);
   }
  }
 }
 bool testPivot(Bits& absent,Bits& unavailable,uint32_t& forced)const{
  while(true){bool change=false;
   for(int h=0;h<20;h++){int num=0,left=-1;
    for(int j=0;j<(int)absent.size();j++){uint64_t b=hostGroups[h][j]&~absent[j];if(b){num+=__builtin_popcountll(b);left=64*j+__builtin_ctzll(b);}}
    if(!num)return false;
    if(num==1&&!(forced>>h&1)){forced|=1<<h;change=true;
     for(int j=0;j<(int)absent.size();j++)absent[j]|=colliding[left][j];
     for(int k=0;k<width;k++)unavailable[k]|=hosts[left].banned[k];
    }
   }
   if(!change)return true;
  }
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
 void advance(int q,const Bits& previous,vector<int> active,vector<int> cover,array<int,5> filled,int depth,vector<int>& selection,Bits missing,uint32_t forced){
  if(++nodes>limit){timeout=true;return;}
  auto& cand=candidates[q];int h=cand.h;Bits forbidden=previous;for(int v:occupied[q])unite(forbidden,contains[v]);for(int j:sharePairs[q])place(forbidden,j);++filled[h];
  for(int j=0;j<(int)missing.size();j++)missing[j]|=cuts[q][j];
  if(!testPivot(missing,forbidden,forced)){++terminal;return;}
  for(int u:cand.m){
   auto it=find(active.begin(),active.end(),u);
   if(it==active.end()){
    if(active.size()==32){++terminal;return;} // fifteen known nonmaxima and seventeen future rays
    unite(forbidden,new_mark[u]);
    for(int v:active)for(int t:sec(u,v))unite(forbidden,point[t]);
    active.push_back(u);cover.push_back(1<<h);
   }else cover[it-active.begin()]|=1<<h;
  }
  selection.push_back(q);
  if(depth==40){witness=selection;selection.pop_back();return;}
  if(filled[h]==8){for(int i=0;i<width;i++)forbidden[i]|=color[h][i];}
  int nbest=std::numeric_limits<int>::max();const Bits* best=nullptr;
  for(size_t j=0;j<active.size();j++)for(int i=0;i<5;i++)if(!(cover[j]&(1<<i))){
   const Bits& set=slot[i][active[j]];int total=0;
   for(int k=lowword[i];k<=highword[i];k++){total+=__builtin_popcountll(set[k]&~forbidden[k]);if(total>=nbest)break;}
   if(!total){++terminal;selection.pop_back();return;}
   if(total<nbest){nbest=total;best=&set;}
  }
  if(best==nullptr)for(int i=0;i<5;i++)if(filled[i]<8){best=&color[i];break;}
  if(!best){throw runtime_error("cover arithmetic");}
  for(int k=0;k<width&&witness.empty()&&!timeout;k++){
   uint64_t v=(*best)[k]&~forbidden[k];while(v&&witness.empty()&&!timeout){int b=__builtin_ctzll(v);v&=v-1;advance(64*k+b,forbidden,active,cover,filled,depth+1,selection,missing,forced);}
  }
  selection.pop_back();
 }
 array<Bits,5> color;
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
   for(int t=0;t<4;t++)for(int i=0;i<t;i++){for(int k:shared[key(a[i],a[t])])ban.push_back(k);for(int k:sec(a[i],a[t]))ordinary.push_back(k);}
   sort(ordinary.begin(),ordinary.end());ordinary.erase(unique(ordinary.begin(),ordinary.end()),ordinary.end());
   if(ordinary.size()!=9)throw runtime_error("not a quadrangle");
   copy(ordinary.begin(),ordinary.end(),occupied[j].begin());
  }
  for(const auto&b:doubles)for(int h=0;h<5;h++)if(find(b.begin(),b.end(),core[h])!=b.end())for(int v:b)originally_seen[v]|=1<<h;
  lowword.resize(5,width);highword.resize(5,-1);
  for(int h=0;h<5;h++)for(int k=0;k<width;k++)if(color[h][k]){lowword[h]=min(lowword[h],k);highword[h]=max(highword[h],k);}
  computePivotDomains();
 }
 int size(){return candidates.size();}
 int run(ostream& trace,int cid){vector<int> active(core.begin()+5,core.end()),covered;for(int v:active)covered.push_back(originally_seen[v]);
  int best=1<<30,ch=0,cm=0;for(int v:active)for(int h=0;h<5;h++)if(!(originally_seen[v]>>h&1)){
   int deg=0;for(auto x:slot[h][v])deg+=__builtin_popcountll(x);if(deg<best){best=deg;ch=h;cm=v;}}
  Bits zero(width);array<int,5> fill{};vector<int> sel;int tried=0;
  for(int k=0;k<width&&!timeout&&witness.empty();k++){uint64_t s=slot[ch][cm][k];while(s&&!timeout&&witness.empty()){int j=__builtin_ctzll(s);s&=s-1;tried++;advance(64*k+j,zero,active,covered,fill,1,sel,Bits((hosts.size()+63)/64),0);}}
  trace<<cid<<' '<<pivot<<' '<<size()<<' '<<ch<<' '<<cm<<' '<<best<<' '<<tried<<' '<<nodes<<' '<<terminal<<' '<<(timeout?"open":witness.empty()?"excluded":"possible")<<'\n'<<flush;return tried;
 }
};
