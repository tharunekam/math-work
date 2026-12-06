// Exact ordinary and erasure-resilient defining-set spectra on prime moment curves.
// Compile with c++ -O3 -std=c++17 moment_defining_spectrum.cpp -o moment_defining_spectrum.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>
using std::vector;
using U = std::uint32_t;
using Word = std::uint64_t;
using Point = std::array<int,3>;

int main(int argc,char **argv) {
  if(argc!=2) return 2;
  const int p=std::atoi(argv[1]);
  if(p<5 || p>23) return 2;
  for(int i=2;i*i<=p;i++) if(p%i==0)return 2;
  auto mod=[&](int x){int r=x%p;return r<0?r+p:r;};
  vector<int> inverse(p,0),point_id(p*p*p,-2);
  for(int a=1;a<p;a++)for(int b=1;b<p;b++)if(a*b%p==1)inverse[a]=b;
  vector<Point> g(p);
  for(int a=0;a<p;a++){g[a]={a,mod(a*a),mod(a*a*a)};point_id[a+p*(g[a][1]+p*g[a][2])]=-1;}
  int ambient=0;
  for(int &v:point_id)if(v==-2)v=ambient++;
  const int words=(ambient+63)/64;
  // Each normalized subset contains parameters 0 and 1; the remaining bits are free.
  const int n=p-2;const U sizes=U{1}<<n;
  vector<vector<std::pair<U,Word>>> by_word(words);
  auto record=[&](const Point &net,int copies,U support){
    int a=mod(net[0]*inverse[copies]),b=mod(net[1]*inverse[copies]),c=mod(net[2]*inverse[copies]);
    int id=point_id[a+p*(b+p*c)];if(id<0)return;
    by_word[id/64].push_back({support>>2,Word{1}<<(id%64)});
  };
  for(int a=0;a<p;a++)for(int b=a;b<p;b++)for(int c=b;c<p;c++){
    Point triple;for(int j=0;j<3;j++)triple[j]=g[a][j]+g[b][j]+g[c][j];
    U pos=(U{1}<<a)|(U{1}<<b)|(U{1}<<c);record(triple,3,pos);
    for(int d=0;d<p;d++){
      Point two;for(int j=0;j<3;j++)two[j]=triple[j]-g[d][j];
      U mask=pos|(U{1}<<d);record(two,2,mask);
      for(int e=d;e<p;e++){Point one;for(int j=0;j<3;j++)one[j]=two[j]-g[e][j];record(one,1,mask|(U{1}<<e));}
    }
  }
  vector<unsigned char> defining(sizes,1),depth(sizes,0);
  vector<Word> reachable(sizes);
  for(int w=0;w<words;w++){
    std::fill(reachable.begin(),reachable.end(),Word{0});
    for(const auto &entry: by_word[w])reachable[entry.first]|=entry.second;
    for(U step=1;step<sizes;step<<=1)
      for(U low=0;low<sizes;low+=2*step)
        for(U j=0;j<step;j++)reachable[low+step+j]|=reachable[low+j];
    Word target=~Word{0}; if(w==words-1 && ambient%64)target=(Word{1}<<(ambient%64))-1;
    for(U i=0;i<sizes;i++)if(reachable[i]!=target)defining[i]=0;
  }
  auto normalize=[&](U full){
    if(__builtin_popcount(full)<2)return U{0};
    int a=__builtin_ctz(full), b=__builtin_ctz(full&(full-1)), s=inverse[b-a];U out=0;
    while(full){int x=__builtin_ctz(full);full&=full-1;out|=U{1}<<mod((x-a)*s);}
    return out>>2;
  };
  vector<vector<std::uint64_t>> counts(p+1,vector<std::uint64_t>(p+1));
  vector<vector<U>> sample(p+1,vector<U>(p+1));
  for(int k=2;k<=p;k++)for(U mask=0;mask<sizes;mask++){
    if(__builtin_popcount(mask)!=k-2)continue;
    U full=(mask<<2)|3;
    if(defining[mask]){
      int best=p;
      for(U v=mask;v;v&=v-1)best=std::min(best,int(depth[mask^(v&-v)]));
      best=std::min(best,int(depth[normalize(full^1)]));
      best=std::min(best,int(depth[normalize(full^2)]));
      depth[mask]=1+best;
    }
    auto d=depth[mask];
    if(!counts[k][d])sample[k][d]=full;
    counts[k][d]++;
  }
  std::cout<<"{\n  \"prime\": "<<p<<", \"outsiders\": "<<ambient<<", \"normalized_subsets\": "<<sizes
           <<",\n  \"histogram_columns\": [\"size\",\"minimum_deletions_to_allow_an_outsider\",\"all_subsets\",\"example_parameter_mask\"],\n  \"histogram\": [";
  bool first=true;
  for(int k=2;k<=p;k++)for(int d=0;d<=p;d++)if(counts[k][d]){
    auto top=counts[k][d]*p*(p-1),bot=std::uint64_t(k)*(k-1);if(top%bot)return 3;
    std::cout<<(first?"":",")<<"\n    ["<<k<<","<<d<<","<<top/bot<<","<<sample[k][d]<<"]";first=false;
  }
  std::cout<<"\n  ]\n}\n";
}
