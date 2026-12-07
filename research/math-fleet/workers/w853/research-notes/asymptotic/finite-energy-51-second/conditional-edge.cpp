#include <optional>
#include <map>
#include <fstream>
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <limits>
#include <unordered_map>
#include <vector>
using namespace std;
using Score = int64_t;
constexpr Score absent = numeric_limits<Score>::min()/4;
struct Edge { int source, target, column; };
struct Layer { int row; vector<uint64_t> keys, next; vector<Edge> edges; vector<int> offsets; };
struct Problem {
  int n,L,r=0,k;
  vector<vector<vector<Score>>> costs;
  vector<Layer> layers; vector<vector<Score>> H;
  Problem(int order,int energy,int dim): n(order),L(energy),k(dim),costs(n,vector<vector<Score>>(n,vector<Score>(k))) {
    while((r+1)*(r+2)<=L) ++r;
    if(2*r+1>30)throw domain_error("mask width");
    int scale=L+1;
    vector<uint64_t> current={(1<<r)-1};
    current[0]*=scale;
    for(int i=1;i<n;i++){
      Layer l; l.row=i;l.keys=current;
      unordered_map<uint64_t,int> seen; unordered_map<int,int> floorCache;
      for(int id=0;id<(int)current.size();id++){
        l.offsets.push_back(l.edges.size());uint64_t key=current[id];int e=key%scale,mask=key/scale;
        for(int j=max(1,i-r);j<=min(n-1,i+r);j++){
          int bit=1<<(j-i+r); if(mask&bit)continue;int used=mask|bit;if(!(used&1))continue;
          int m=used>>1, E=e+(j-i)*(j-i); if(E>L)continue;
          auto [it,newFloor]=floorCache.try_emplace(m,0);
          if(newFloor){int next=i+1;
            for(int c=max(1,i+1-r);c<=min(n-1,i+r);c++)
              if(!(m&(1<<(c-i-1+r)))){int delta=c-next++;it->second+=delta*delta;}
          }
          if(E+it->second>L||(i==n-1&&E!=L))continue;
          uint64_t nextKey=uint64_t(m)*scale+E;
          auto [t,add]=seen.try_emplace(nextKey,(int)l.next.size());
          if(add)l.next.push_back(nextKey);
          l.edges.push_back({id,t->second,j});
        }
      }
      l.offsets.push_back(l.edges.size());current=l.next;layers.push_back(move(l));
    }
    if(current.size()!=1)throw domain_error("terminal");
  }
  vector<vector<Score>> linear(const vector<Score>&dir)const{
    vector<vector<Score>> out(n,vector<Score>(n));__int128 maxval=0;
    for(int i=1;i<n;i++)for(int j=max(1,i-r);j<=min(n-1,i+r);j++){
      __int128 z=0;for(int h=0;h<k;h++)z+=(__int128)dir[h]*costs[i][j][h];
      maxval=max(maxval,z<0?-z:z);if(maxval*(n-1)>=-absent)throw overflow_error("linear score");
      out[i][j]=(Score)z;
    }return out;
  }
  pair<Score,vector<int>> best(const vector<Score>&dir,const vector<int>&fixed)const{
    auto cost=linear(dir);vector<vector<uint8_t>> arg(n);vector<Score>a(1,0);
    for(int i=n-1;i>=1;i--){const auto&l=layers[i-1];vector<Score>b(l.keys.size(),absent);
      arg[i].resize(l.keys.size());
      for(const auto&e:l.edges){if(a[e.target]==absent||(i<=(int)fixed.size()&&e.column!=fixed[i-1]))continue;__int128 big=(__int128)a[e.target]+cost[i][e.column]+(__int128)(dir[2]+dir[3]+dir[4])*H[i-1][&e-l.edges.data()];if(big<=absent||big>=-absent)throw overflow_error("node linear score");Score v=(Score)big;if(v>b[e.source]){b[e.source]=v;arg[i][e.source]=e.column;}}
      a.swap(b);
    }
    if(a.front()==absent)return {absent,{}};vector<int> f(n);int s=0;
    for(int i=1;i<n;i++){auto&l=layers[i-1];int j=arg[i][s];f[i]=j;int dest=-1;
      for(int e=l.offsets[s];e<l.offsets[s+1];e++)if(l.edges[e].column==j){dest=l.edges[e].target;break;}
      if(dest<0)throw logic_error("missing maximizer");
      s=dest;}
    return {a[0],f};
  }
};
struct Rule {
 vector<int> prefix; bool strict; vector<Score> offset; vector<vector<Score>> coefficients;
};
vector<Rule> rules;
struct Applied {
 const Rule* rule;
 vector<Score> total;
 vector<vector<unordered_map<int,Score>>> memo;
 Applied(const Rule* r,const vector<int>& labels,int depth,int n):rule(r),total(r->offset),memo(r->offset.size(),vector<unordered_map<int,Score>>(n+1)){
  for(int j=0;j<(int)total.size();j++)for(int d=1;d<depth;d++)total[j]+=r->coefficients[j][d]*labels[d];
 }
 Score lower(Problem&p,int k,int i,int s){
  if(i==p.n)return 0;auto& a=memo[k][i];auto q=a.find(s);if(q!=a.end())return q->second;
  const auto& layer=p.layers[i-1];Score best=-absent;
  for(int e=layer.offsets[s];e<layer.offsets[s+1];e++){auto edge=layer.edges[e];Score tail=lower(p,k,i+1,edge.target);if(tail==-absent)continue;best=min(best,tail+rule->coefficients[k][i]*edge.column);}
  a.emplace(s,best);return best;
 }
 bool closes(Problem&p,int i,int s){
  for(int k=0;k<(int)total.size();k++){auto rem=lower(p,k,i,s);if(rem==-absent||(__int128)(total[k]+rem)*256*p.n*p.n>(__int128)1000000000*p.L)return true;}return false;
 }
 void take(int i,int label,int sign){for(int k=0;k<(int)total.size();k++)total[k]+=sign*rule->coefficients[k][i]*label;}
};
map<vector<int>,const Rule*> ruleMap;
void loadRules(const string& file,int n){ifstream f(file);int k;f>>k;if(!f)throw runtime_error("missing rule file");rules.resize(k);for(auto&r:rules){int depth,arrays;f>>depth>>r.strict>>arrays;r.prefix.resize(depth);for(int&v:r.prefix)f>>v;for(int a=0;a<arrays;a++){Score base;f>>base;r.offset.push_back(base);vector<Score> c(n);for(auto&x:c)f>>x;__int128 maxsum=abs(base);for(auto x:c)maxsum+=(__int128)abs(x)*n;if(maxsum>=-absent)throw overflow_error("conditional affine form");r.coefficients.push_back(c);}if(!f||!ruleMap.emplace(r.prefix,&r).second)throw runtime_error("bad rule");}}

struct Enumerate {
 vector<Applied*> active;unsigned long long directCuts=0,affineCuts=0;
 Problem& p; int K,N,E,Kdir=0,cnt=0; uint64_t visits=0,leaves=0,cap,visitCap;
 vector<vector<Score>> dirs,targets; vector<vector<vector<Score>>> pref;vector<vector<Score>> suf;
 vector<Score> cumulative;vector<int> f;bool limited=false;
 Enumerate(Problem& prob,uint64_t lc,uint64_t vc):p(prob),K(p.k),N(p.n),E(p.L),cap(lc),visitCap(vc),f(N,0){}
 void solve(){
  int tests;cin>>tests>>Kdir;vector<vector<Score>> T(tests,vector<Score>(K));for(auto&t:T)for(auto&x:t)cin>>x;
  if(tests>=60||tests<=0)throw logic_error("cell mask");dirs.resize(Kdir,vector<Score>(K));targets.resize(Kdir,vector<Score>(tests));
  for(int a=0;a<Kdir;a++){for(auto&x:dirs[a]){cin>>x;if(x<0)throw logic_error("negative axis");}for(int z=0;z<tests;z++){__int128 v=0;for(int k=0;k<K;k++)v+=(__int128)dirs[a][k]*T[z][k];if(v<=absent||v>=-absent)throw overflow_error("targets");targets[a][z]=v;}}
  pref.resize(N);suf.resize(N+1);for(int i=1;i<N;i++)suf[i].assign(p.layers[i-1].keys.size()*Kdir,absent);suf[N].assign(Kdir,0);
  for(int a=0;a<Kdir;a++){auto cost=p.linear(dirs[a]);Score node=dirs[a][2]+dirs[a][3]+dirs[a][4];
   for(int i=N-1;i>=1;i--){const auto& layer=p.layers[i-1];if(pref[i].empty())pref[i].assign(N,vector<Score>(Kdir));
    for(int j=1;j<N;j++)pref[i][j][a]=cost[i][j];
    for(const auto&e:layer.edges){auto cur=suf[i+1][e.target*Kdir+a];if(cur==absent)continue;__int128 v=(__int128)cur+cost[i][e.column]+(__int128)node*p.H[i-1][&e-layer.edges.data()];if(v<=absent||v>=-absent)throw overflow_error("cum");auto&ref=suf[i][e.source*Kdir+a];ref=max(ref,(Score)v);}
   }
  }
  cumulative.assign(Kdir,0);dfs(1,0,(uint64_t(1)<<tests)-1);cerr<<"summary "<<visits<<" "<<leaves<<" "<<limited<<" "<<Kdir<<" "<<tests<<endl;
 }
 void dfs(int i,int id,uint64_t mask){
  if(!mask||limited)return;if(++visits>visitCap){limited=true;return;}if(suf[i][id*Kdir]==absent)return;
  for(int a=0;a<Kdir&&mask;a++){Score ub=cumulative[a]+suf[i][id*Kdir+a];uint64_t m=mask;while(m){int j=__builtin_ctzll(m);m&=m-1;if(ub<targets[a][j])mask&=~(uint64_t(1)<<j);}}
  if(!mask)return;
  const Rule* rule=nullptr;
  if(i>=2&&i<=12){vector<int> key(f.begin()+1,f.begin()+i);auto it=ruleMap.find(key);if(it!=ruleMap.end())rule=it->second;}
  if(rule&&rule->strict){++directCuts;return;}
  for(auto a:active)if(a->closes(p,i,id)){++affineCuts;return;}
  optional<Applied> guard;
  if(rule&&!rule->offset.empty()){guard.emplace(rule,f,i,N);if(guard->closes(p,i,id)){++affineCuts;return;}active.push_back(&*guard);}
  if(i==N){++leaves;if(leaves>cap){limited=true;return;}for(int j=1;j<N;j++)if(f[j]!=j)cout<<j<<':'<<f[j]<<',';cout<<' '<<mask<<'\n';return;}
  auto&lay=p.layers[i-1];
  for(int e=lay.offsets[id];e<lay.offsets[id+1]&&!limited;e++){auto& ed=lay.edges[e];int j=ed.column;auto H=p.H[i-1][e];f[i]=j;for(int a=0;a<Kdir;a++)cumulative[a]+=pref[i][j][a]+(dirs[a][2]+dirs[a][3]+dirs[a][4])*H;for(auto v:active)v->take(i,j,1);dfs(i+1,ed.target,mask);for(auto v:active)v->take(i,j,-1);for(int a=0;a<Kdir;a++)cumulative[a]-=pref[i][j][a]+(dirs[a][2]+dirs[a][3]+dirs[a][4])*H;}
  if(guard)active.pop_back();
 }
};
int main(int argc,char**argv){
 ios::sync_with_stdio(false);cin.tie(nullptr);int n,L,k;if(!(cin>>n>>L>>k))return 2;Problem p(n,L,k);loadRules(argv[3],n);
 for(int i=1;i<n;i++)for(int j=1;j<n;j++)for(int h=0;h<k;h++)cin>>p.costs[i][j][h];
 for(const auto&l:p.layers){p.H.emplace_back(l.edges.size());for(size_t x=0;x<l.edges.size();x++){uint64_t key,next;int label;Score H;const auto&e=l.edges[x];if(!(cin>>key>>next>>label>>H)||key!=l.keys[e.source]||next!=l.next[e.target]||label!=e.column)throw logic_error("edge identity");p.H.back()[x]=H;}}
 Enumerate e(p,argc>1?stoull(argv[1]):10000,argc>2?stoull(argv[2]):100000000);e.solve();cerr<<"conditional "<<e.directCuts<<" "<<e.affineCuts<<endl;return e.limited?3:0;
}
