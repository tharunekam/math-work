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
  U adj[56]{};int best=0; long long nodes=0;
  void go(U p,int depth){
    nodes++;if(!p){best=max(best,depth);return;}
    array<int,56> verts{},labels{};int n=0,colour=0;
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
// Return a lexicographic-order mask, stabilizer size and a canonical key.
struct Space{
  int n,idx[8][8][8]{};vector<array<int,3>> faces,wire;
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
  U decode(U raw){U ans=0;for(U s=raw;s;s&=s-1){auto [i,j,k]=wire[countr_zero(s)];ans|=bit(i,j,k);}return ans;}
  pair<U,int> canonical(U g){
    U key=~U(0);int aut=0;for(const auto& p:perms){U im=0;for(U s=g;s;s&=s-1)im|=U(1)<<p[countr_zero(s)];key=min(key,im);aut+=im==g;}
    check(aut>0&&perms.size()%aut==0);return {key,perms.size()/aut};
  }
};
struct Cover{
  vector<int> constraints;int e,maxMissing;long long choose[22][22]{},raw[57]{};
  Cover(Space& seven,U g,int edges):e(edges),maxMissing(21+edges-35){
    int p[7][7]{},c=0;for(int i=0;i<7;i++)for(int j=i+1;j<7;j++)p[i][j]=p[j][i]=c++;
    for(U s=g;s;s&=s-1){auto[i,j,k]=seven.faces[countr_zero(s)];constraints.push_back((1<<p[i][j])|(1<<p[j][k])|(1<<p[i][k]));}
    for(int i=0;i<=21;i++){choose[i][0]=1;for(int j=1;j<=i;j++)choose[i][j]=choose[i-1][j]+choose[i-1][j-1];}
  }
  void cover(int excluded,int forced){
    int used=popcount(unsigned(excluded));if(used>maxMissing)return;
    int branch=0,least=4;for(int q:constraints)if(!(q&excluded)){
      int choices=q&~forced,n=popcount(unsigned(choices));if(!n)return;
      if(n<least){least=n;branch=choices;}
    }
    if(!branch){int free=21-used-popcount(unsigned(forced));
      for(int extra=0;extra<=min(free,maxMissing-used);extra++)raw[e+21-used-extra]+=choose[free][extra];return;}
    while(branch){int b=branch&-branch;branch^=b;cover(excluded|b,forced);forced|=b;}
  }
};
int main(){
  Space s7(7),s8(8);set<U> oldSeen,newSeen;map<int,long long> pointed,fromRows,unpointed;
  int n,e,a,best=-1;U raw;long long nodes=0;
  while(cin>>n>>raw>>e>>a){check(e==popcount(raw));if(n==7 && e<22)continue;
    Space& space=n==7?s7:s8;U g=space.decode(raw);for(U q:space.tetra)check((q&g)!=q);
    auto [key,mult]=space.canonical(g);
    if(n==7){check(oldSeen.insert(key).second);Cover cov(s7,g,e);cov.cover(0,0);
      for(int h=35;h<57;h++)if(cov.raw[h])pointed[h]+=8LL*mult*cov.raw[h];continue;}
    check(n==8&&newSeen.insert(key).second&&e>=35);array<int,8> degree{};
    for(U t=g;t;t&=t-1){auto[i,j,k]=space.faces[countr_zero(t)];degree[i]++;degree[j]++;degree[k]++;}
    int m=count_if(degree.begin(),degree.end(),[&](int d){return e-d>=22;});check(m>0);fromRows[e]+=mult*m;unpointed[e]+=mult;
    vector<pair<int,int>> dirs;for(int i=0;i<8;i++)for(int j=0;j<8;j++)if(i!=j)dirs.emplace_back(i,j);
    Clique c;for(int u=0;u<56;u++)for(int v=0;v<56;v++)if(u!=v){auto[i,j]=dirs[u];auto[k,l]=dirs[v];if(i==l&&j==k)continue;
      if(i==k&&(g&space.bit(i,j,l)))continue;c.adj[u]|=U(1)<<v;}
    c.go((U(1)<<56)-1,0);check(c.best==a);nodes+=c.nodes;best=max(best,2*e+a);
  }
  check(oldSeen.size()==90&&!newSeen.empty()&&fromRows==pointed&&best>=93);
  cout<<"{\"parents\":"<<oldSeen.size()<<",\"ordinary_orbits\":"<<newSeen.size()<<",\"best\":"<<best<<",\"clique_nodes\":"<<nodes<<",\"labelled_and_marked\":[";
  bool comma=false;for(auto[e,c]:unpointed){if(comma)cout<<",";comma=true;cout<<"["<<e<<","<<c<<","<<pointed[e]<<"]";}cout<<"]}\n";
}
