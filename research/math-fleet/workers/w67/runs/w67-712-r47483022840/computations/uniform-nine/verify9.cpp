// Independent verifier. Input: one (colex ordinary mask, edges, maximum arcs)
// triple per line. The ordinary census instead starts with the graph link at
// a fixed labelled vertex. Arc optima are maximum cliques in compatibility graphs.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <stdexcept>
#include <vector>
using namespace std;
using U=__uint128_t;
int low(U x){auto lo=uint64_t(x);return lo?countr_zero(lo):64+countr_zero(uint64_t(x>>64));}
int card(U x){return popcount(uint64_t(x))+popcount(uint64_t(x>>64));}
U parse(const string& s){U x=0;for(char c:s){if(c<'0'||c>'9')throw runtime_error("bad mask");x=10*x+(c-'0');}return x;}

void check(bool a){if(!a)throw runtime_error("verification failed");}
struct Clique{
  U adj[72]{};int best=0; long long nodes=0;
  void go(U p,int depth){
    nodes++;if(!p){best=max(best,depth);return;}
    array<int,72> verts{},labels{};int n=0,colour=0;
    U remain=p;
    while(remain){++colour;U layer=remain;while(layer){
      int v=low(layer);U b=U(1)<<v;verts[n]=v;labels[n++]=colour;
      remain^=b;layer&=~b;layer&=~adj[v];
    }}
    for(int k=n-1;k>=0;k--){if(depth+labels[k]<=best)return;
      int v=verts[k];go(p&adj[v],depth+1);p^=U(1)<<v;
    }
  }
};
// Return a lexicographic-order mask, stabilizer size and a canonical key.
struct Space{
  int n,idx[9][9][9]{};vector<array<int,3>> faces,wire;
  vector<U> tetra;vector<vector<unsigned char>> perms;
  explicit Space(int size):n(size){
    for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)for(int k=j+1;k<n;k++){
      auto id=faces.size();array<int,3> t={i,j,k};faces.push_back(t);
      do{idx[t[0]][t[1]][t[2]]=id;}while(next_permutation(t.begin(),t.end()));}
    for(int k=2;k<n;k++)for(int j=1;j<k;j++)for(int i=0;i<j;i++)wire.push_back({i,j,k});
    for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)for(int k=j+1;k<n;k++)for(int l=k+1;l<n;l++)
      tetra.push_back(bit(i,j,k)|bit(i,j,l)|bit(i,k,l)|bit(j,k,l));
    vector<int> p(n);iota(p.begin(),p.end(),0);do{
      vector<unsigned char> pi;for(auto [i,j,k]:faces)pi.push_back(idx[p[i]][p[j]][p[k]]);perms.push_back(move(pi));
    }while(next_permutation(p.begin(),p.end()));
  }
  U bit(int i,int j,int k){return U(1)<<idx[i][j][k];}
  U decode(U raw){U ans=0;for(U s=raw;s;s&=s-1){auto [i,j,k]=wire[low(s)];ans|=bit(i,j,k);}return ans;}
  pair<U,int> canonical(U g){
    U key=~U(0);int aut=0;for(const auto& p:perms){U im=0;for(U s=g;s;s&=s-1)im|=U(1)<<p[low(s)];key=min(key,im);aut+=im==g;}
    check(aut>0&&perms.size()%aut==0);return {key,perms.size()/aut};
  }
};
// Independent apex extension count by cardinality-ordered direct pair-mask iteration.
int main(){
  Space old(8),fresh(9);set<U> oldKeys,newKeys;map<int,long long> pointed,rebuilt,counts;
  int n,e,a,best=-1;string token;long long nodes=0;
  while(cin>>n>>token>>e>>a){U raw=parse(token);check(e==card(raw));if(n==8&&e<36)continue;
    Space& space=n==8?old:fresh;U g=space.decode(raw);for(U q:space.tetra)check((q&g)!=q);
    auto [key,mult]=space.canonical(g);
    if(n==8){check(oldKeys.insert(key).second);int p[8][8]{},id=0;vector<unsigned> cuts;
      for(int i=0;i<8;i++)for(int j=i+1;j<8;j++)p[i][j]=p[j][i]=id++;
      for(U s=g;s;s&=s-1){auto[i,j,k]=old.faces[low(s)];cuts.push_back((1u<<p[i][j])|(1u<<p[i][k])|(1u<<p[j][k]));}
      for(int absent=1;absent<=28+e-53;absent++){
        unsigned x=(1u<<absent)-1;long long ext=0;
        while(x<(1u<<28)){bool legal=all_of(cuts.begin(),cuts.end(),[&](unsigned t){return (t&x)!=0;});ext+=legal;
          unsigned b=x&-x,y=x+b;x=(((x^y)>>2)/b)|y;}
        if(ext)pointed[e+28-absent]+=9LL*mult*ext;
      }
      continue;
    }
    check(n==9&&e>=53&&newKeys.insert(key).second);array<int,9>d{};for(U s=g;s;s&=s-1){auto[i,j,k]=fresh.faces[low(s)];d[i]++;d[j]++;d[k]++;}
    int eligible=count_if(d.begin(),d.end(),[&](int x){return e-x>=36;});
    check(eligible>0);rebuilt[e]+=mult*eligible;counts[e]+=mult;
    vector<pair<int,int>> dirs;for(int i=0;i<9;i++)for(int j=0;j<9;j++)if(i!=j)dirs.push_back({i,j});
    Clique c;for(int u=0;u<72;u++)for(int v=0;v<72;v++)if(u!=v){
      auto [i,j]=dirs[u];auto [k,l]=dirs[v];if(i==l&&j==k)continue;if(i==k&&(g&fresh.bit(i,j,l)))continue;c.adj[u]|=U(1)<<v;}
    c.go((U(1)<<72)-1,0);check(c.best==a);nodes+=c.nodes;best=max(best,2*e+a);
  }
  check(oldKeys.size()==6&&rebuilt==pointed&&best>=135);
  cout<<"{\"parents\":"<<oldKeys.size()<<",\"orbits\":"<<newKeys.size()<<",\"max_score\":"<<best<<",\"clique_nodes\":"<<nodes<<",\"ordinary_labelled_and_marked\":[";
  bool comma=false;for(auto[e,count]:counts){if(comma)cout<<",";comma=true;cout<<"["<<e<<","<<count<<","<<pointed[e]<<"]";}cout<<"]}\n";
}
