// Exhaustive cutoff for a partial translation-invariant Steiner operation on F3^7.
// `defect[r]` is the ternary label x+y+z for every pair difference r, or -1.
// Return 1 when a generated hull contains 28 points, 2 when a noncollinear
// hull is fully determined and has an incompatible size. Store an offending seed.
#include <algorithm>
#include <array>
#include <cstdint>
namespace {
constexpr int n=2187;
short add[n][n], sub[n][n], neg[n];
void init() {
 static bool ready=false;
 if (ready) return;
 for (int x=0;x<n;++x) for (int y=0;y<n;++y) {
  int a=x,b=y,s=0;
  for (int p=1;p<n;p*=3) {s+=((a+b)%3)*p;a/=3;b/=3;}
  add[x][y]=s;
 }
 for (int x=0;x<n;++x) neg[x]=add[x][x];
 for (int x=0;x<n;++x) for(int y=0;y<n;++y) sub[x][y]=add[x][neg[y]];
 ready=true;
}
}
extern "C" int check_partial(const short* defect,int* witness) {
 init(); int tick=0; std::array<int,n> marked{}; std::array<short,28> points{};
 for(int a=1;a<n;++a) for(int b=a+1;b<n;++b) {
  if(defect[a]<0 && defect[b]<0 && defect[sub[a][b]]<0) continue;
  // Root the unordered triangle at each of its vertices. Test the smallest sorted
  // pair to avoid three repetitions, including when an affine triple is fixed.
  const int ba=sub[b][a], ab=neg[ba];
  auto before=[a,b](int x,int y){if(x>y)std::swap(x,y);return x<a||(x==a&&y<b);};
  if(before(neg[a],ba)||before(neg[b],ab))continue;
  ++tick; points[0]=0;points[1]=a;points[2]=b;marked[0]=marked[a]=marked[b]=tick;
  int size=3;bool missing=false;
  for(int i=0;i<size;++i)for(int j=0;j<i;++j){
   int x=points[i],y=points[j],d=defect[sub[x][y]];
   if(d<0){missing=true;continue;}
   int z=sub[d][add[x][y]];
   if(marked[z]==tick)continue;
   marked[z]=tick;points[size++]=z;
   if(size==28){witness[0]=a;witness[1]=b;witness[2]=28;return 1;}
  }
  if(!missing&&size>3&&size<27){witness[0]=a;witness[1]=b;witness[2]=size;return 2;}
 }
 return 0;
}

#include <map>
#include <set>
#include <vector>
// Further necessary condition for 27-point planes: every coset of a known 2D
// long support belongs to a unique three-dimensional vector-plane coset.
extern "C" int check_host_forcing(const short* D, int* witness, int* forced) {
 init(); using namespace std;
 auto project=[](int v){return min(v,int(neg[v]));};
 vector<int> available; vector<array<int,9>> G; vector<int> values;
 map<int,int> holes;array<bool,n> handled{};
 for(int u=1;u<n;++u){if(D[u]>=0)available.push_back(u);if(D[u]<=0||handled[u])continue;
  int d=D[u],hole=project(d);if(holes.count(hole)){witness[0]=u;witness[1]=d;return 1;}
  holes[hole]=G.size();array<int,9> g{0,u,neg[u],d,neg[d],add[u][d],neg[add[u][d]],sub[u][d],neg[sub[u][d]]};sort(g.begin(),g.end());
  for(int v:g)if(v && project(v)!=hole){if(D[v]!=d)return 1;handled[v]=true;}
  G.push_back(g);values.push_back(d);
 }
 vector<array<short,n>> cosets(G.size());vector<array<short,n>> host(G.size());vector<bool> known(G.size(),false);
 for(size_t k=0;k<G.size();++k){for(int x=0;x<n;++x){int r=n;for(int y:G[k])r=min(r,int(add[x][y]));cosets[k][x]=r;}}
 array<int,n> marked{};array<short,28> X{};int tick=0;
 array<int,n> stamp{},count{},sum{};int clock=0;
 for(size_t i=0;i<available.size();++i)for(size_t j=i+1;j<available.size();++j){
  int a=available[i],b=available[j];++tick;X[0]=0;X[1]=a;X[2]=b;marked[0]=marked[a]=marked[b]=tick;int size=3;
  for(int k=0;k<size;++k)for(int l=0;l<k;++l){int x=X[k],y=X[l],d=D[sub[x][y]];if(d<0)continue;
    int z=sub[d][add[x][y]];if(marked[z]!=tick){marked[z]=tick;X[size++]=z;if(size==28){witness[0]=a;witness[1]=b;return 2;}}}
  if(size<4)continue;
  for(size_t g=0;g<G.size();++g){++clock;bool force=false;
    for(int k=0;k<size;++k){int x=X[k],z=cosets[g][x];if(stamp[z]!=clock){stamp[z]=clock;count[z]=0;sum[z]=0;}
      ++count[z];sum[z]=add[sum[z]][x];if(count[z]>3 || (count[z]==3&&sum[z]!=values[g])){force=true;break;}}
    if(!force)continue;
    int extra=-1;for(int k=0;k<size;++k)if(!binary_search(G[g].begin(),G[g].end(),X[k])){extra=X[k];break;}
    if(extra<0)continue;
    auto& H=host[g];
    if(!known[g]){
      for(int y:G[g]){H[y]=1;H[add[y][extra]]=1;H[sub[y][extra]]=1;}
      known[g]=true;++*forced;
      for(size_t h=0;h<G.size();++h){int common=0;for(int y:G[h])common+=H[y];
        if(common>1&&common<9){witness[0]=a;witness[1]=b;witness[2]=values[g];witness[3]=values[h];return 4;}}
    }
    for(int k=0;k<size;++k)if(!H[X[k]]){witness[0]=a;witness[1]=b;witness[2]=values[g];witness[3]=X[k];return 3;}
  }
 }
 return 0;
}
