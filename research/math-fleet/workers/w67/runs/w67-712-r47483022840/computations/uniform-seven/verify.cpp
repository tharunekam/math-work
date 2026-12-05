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
using U=uint64_t;
void check(bool a){if(!a)throw runtime_error("verification failed");}
struct Clique{
  U adj[42]{};int best=0; long long nodes=0;
  void go(U p,int depth){
    nodes++;if(!p){best=max(best,depth);return;}
    array<int,42> verts{},labels{};int n=0,colour=0;
    U remain=p;
    while(remain){++colour;U layer=remain;while(layer){
      int v=countr_zero(layer);U b=U(1)<<v;verts[n]=v;labels[n++]=colour;
      remain^=b;layer&=~b;layer&=~adj[v];
    }}
    for(int k=n-1;k>=0;k--){if(depth+labels[k]<=best)return;
      int v=verts[k];go(p&adj[v],depth+1);p^=U(1)<<v;
    }
  }
};
int main(){
  // Index independent working masks lexicographically; convert each input on read.
  int idx[7][7][7]{},pairno[6][6]{},cnt=0;vector<array<int,3>> tri,wire;
  for(int i=0;i<7;i++)for(int j=i+1;j<7;j++)for(int k=j+1;k<7;k++){
    std::array<int,3> t={i,j,k};tri.push_back(t);do{idx[t[0]][t[1]][t[2]]=cnt;}while(next_permutation(t.begin(),t.end()));cnt++;
  }
  for(int k=2;k<7;k++)for(int j=1;j<k;j++)for(int i=0;i<j;i++)wire.push_back({i,j,k});
  cnt=0;for(int i=0;i<6;i++)for(int j=i+1;j<6;j++)pairno[i][j]=pairno[j][i]=cnt++;
  vector<array<int,3>> small; for(auto t:tri)if(t[2]<6)small.push_back(t);
  vector<int> ban4;
  for(int skip=0;skip<64;skip++)if(popcount((unsigned)skip)==4){
    int mask=0;for(int b=0;b<20;b++){auto [i,j,k]=small[b];if((skip&((1<<i)|(1<<j)|(1<<k)))==((1<<i)|(1<<j)|(1<<k)))mask|=1<<b;}ban4.push_back(mask);
  }
  vector<char> ok(1<<20,true);for(int q:ban4)for(int s=((1<<20)-1)^q,m=s;;m=(m-1)&s){ok[m|q]=false;if(!m)break;}
  vector<char> done(1<<15);map<int,long long> labelled;
  for(int l=0;l<(1<<15);l++)if(!done[l]){
    array<int,6> p={0,1,2,3,4,5};int mult=0;
    do{int image=0;for(int i=0;i<6;i++)for(int j=i+1;j<6;j++)if(l&(1<<pairno[i][j]))image|=1<<pairno[p[i]][p[j]];
       if(!done[image]){done[image]=true;mult++;}
    }while(next_permutation(p.begin(),p.end()));
    int available=(1<<20)-1;
    for(int b=0;b<20;b++){auto [i,j,k]=small[b];int all=(1<<pairno[i][j])|(1<<pairno[i][k])|(1<<pairno[j][k]);if((l&all)==all)available^=1<<b;}
    for(int g=available;;g=(g-1)&available){
      int e=popcount((unsigned)g)+popcount((unsigned)l);
      if(e>=21 && ok[g])labelled[e]+=mult;
      if(!g)break;
    }
  }
  // Full orbit-stabilizer checks on the supplied rows, independent of the generator's orbit cache.
  array<int,7> p={0,1,2,3,4,5,6};vector<array<int,35>> perms;
  do{array<int,35> action{};for(int w=0;w<35;w++){auto[i,j,k]=tri[w];action[w]=idx[p[i]][p[j]][p[k]];}perms.push_back(action);}
  while(next_permutation(p.begin(),p.end()));
  vector<U> tetra;for(int i=0;i<7;i++)for(int j=i+1;j<7;j++)for(int k=j+1;k<7;k++)for(int l=k+1;l<7;l++)
    tetra.push_back((U(1)<<idx[i][j][k])|(U(1)<<idx[i][j][l])|(U(1)<<idx[i][k][l])|(U(1)<<idx[j][k][l]));
  vector<pair<int,int>> arcs;for(int i=0;i<7;i++)for(int j=0;j<7;j++)if(i!=j)arcs.emplace_back(i,j);
  map<int,long long> recovered;set<U> forms;long long nodes=0;int best=-1;U raw;int e,a;
  while(cin>>raw>>e>>a){
    check(e==popcount(raw)&&e>=21);U g=0;
    for(int w=0;w<35;w++)if((raw>>w)&1){auto[i,j,k]=wire[w];g|=U(1)<<idx[i][j][k];}
    for(U q:tetra)check((g&q)!=q);
    int aut=0;U key=~U(0);
    for(const auto& action:perms){U image=0;for(U s=g;s;s&=s-1)image|=U(1)<<action[countr_zero(s)];aut+=image==g;key=min(key,image);}
    check(aut>0&&5040%aut==0&&forms.insert(key).second);recovered[e]+=5040/aut;
    Clique c;
    for(int u=0;u<42;u++)for(int v=0;v<42;v++)if(u!=v){
      auto [i,j]=arcs[u];auto [k,l]=arcs[v];
      if(i==l&&j==k)continue;
      if(i==k&&(g&(U(1)<<idx[i][j][l])))continue;
      c.adj[u]|=U(1)<<v;
    }
    c.go((U(1)<<42)-1,0);check(c.best==a);nodes+=c.nodes;best=max(best,2*e+a);
  }
  check(!forms.empty()&&recovered==labelled&&best>=62);
  cout<<"{\"orbits\":"<<forms.size()<<",\"independent_clique_nodes\":"<<nodes<<",\"max_score\":"<<best<<",\"labelled_by_edges\":{";
  bool sep=false;for(auto[e,c]:labelled){if(sep)cout<<",";sep=true;cout<<"\""<<e<<"\":"<<c;}cout<<"}}\n";
}
