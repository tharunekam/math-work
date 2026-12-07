#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <limits>
#include <numeric>
#include <string>
#include <vector>

using Vec = std::array<int,12>;
using Wide = __int128_t;
struct Choice {
  std::array<uint16_t,12> y{}, degree{};
  int code{};
  long long diagonal{};
};
struct Ray {
  Vec v{};
  int mass{};
  bool balanced{};
  std::vector<Choice> choices;
  std::vector<int> first;
};
std::array<int,12> neighborhood{};
int total(const Vec &v) { return std::accumulate(v.begin(),v.end(),0); }

bool isBalanced(const Vec &v) {
  int mask=0;
  for(int i=0;i<12;++i) if(v[i]) mask|=1<<i;
  std::vector<int> signatures,representative,mass;
  for(int i=0;i<12;++i)if(v[i]){
    const int key=mask&neighborhood[i];auto it=std::find(signatures.begin(),signatures.end(),key);
    if(it==signatures.end()){signatures.push_back(key);representative.push_back(i);mass.push_back(v[i]);}
    else mass[it-signatures.begin()]+=v[i];
  }
  if(mass.size()!=5||!std::all_of(mass.begin(),mass.end(),[&](int t){return t==mass[0];}))return false;
  for(const int i:representative){int n=0;for(const int j:representative)n+=(neighborhood[i]>>j)&1;if(n!=2)return false;}
  return true;
}

Ray choices(const Vec &v) {
  Ray R;R.v=v;R.mass=total(v);R.balanced=isBalanced(v);
  assert(R.mass>0&&R.mass<32000);
  std::vector<int> sites;
  for(int i=0;i<12;++i){assert(v[i]>=0);if(v[i])sites.push_back(i);}
  const int n=int(sites.size()),count=1<<n;
  std::vector<int> near(n),mass(count),mask(count);
  std::vector<long long> edge(count);
  for(int i=0;i<n;++i)for(int j=0;j<n;++j)near[i]|=((neighborhood[sites[i]]>>sites[j])&1)<<j;
  for(int h=0;h<count;++h){
    if(h){const int j=std::countr_zero((unsigned)h),b=h&(h-1);mass[h]=mass[b]+v[sites[j]];
      mask[h]=mask[b]|(1<<sites[j]);edge[h]=edge[b]+(long long)v[sites[j]]*mass[b&near[j]];}
    const int r=R.mass-2*mass[h];if(r<0)continue;
    for(int k=0;k<=n;++k){
      if(k==n ? r!=0 : (r<=0||(h>>k&1)||r>=2*v[sites[k]]))continue;
      const long long e=4*edge[h]+(k<n?2LL*r*mass[h&near[k]]:0);
      if(50*e>4LL*R.mass*R.mass)continue;
      Choice c;const int p=k<n?sites[k]:12;c.code=13*mask[h]+p;
      int actualMass=0;long long actualEnergy=0;
      for(int i=0;i<12;++i){c.y[i]=i==p?r:2*v[i]*(mask[h]>>i&1);assert(c.y[i]<=2*v[i]);actualMass+=c.y[i];}
      for(int i=0;i<12;++i){int t=0;for(int j=0;j<12;++j)t+=c.y[j]*(neighborhood[i]>>j&1);c.degree[i]=t;
        assert(t==c.degree[i]);actualEnergy+=(long long)t*c.y[i];}
      assert(actualMass==R.mass&&actualEnergy==2*e);c.diagonal=4LL*R.mass*R.mass-25*actualEnergy;R.choices.push_back(c);
    }
  }
  assert(!R.choices.empty());
  std::sort(R.choices.begin(),R.choices.end(),[](const Choice&a,const Choice&b){return a.diagonal>b.diagonal||(a.diagonal==b.diagonal&&a.code<b.code);});
  std::vector<int> dist(R.choices.size(),2*R.mass+1);
  int current=0;
  for(int k=0;k<std::min(14,(int)R.choices.size());++k){
    R.first.push_back(current);dist[current]=-1;long long best=-1;int next=-1;
    for(int j=0;j<(int)dist.size();++j)if(dist[j]>=0){
      int d=0;for(int z=0;z<12;++z)d+=std::abs((int)R.choices[current].y[z]-(int)R.choices[j].y[z]);
      dist[j]=std::min(dist[j],d);
      long long score=16LL*R.mass*dist[j]+R.choices[j].diagonal;
      if(score>best){best=score;next=j;}
    }
    current=next;
  }
  return R;
}

int compatibility(const Choice &a,const Choice &b,long long product){
  long long e=0;for(int k=0;k<12;++k)e+=(long long)a.y[k]*b.degree[k];
  const long long g=product-25*e;
  if(g>0||(g==0&&(a.diagonal>0||b.diagonal>0)))return 2;
  if(g==0)return 1;
  const Wide square=(Wide)g*g,margin=(Wide)a.diagonal*b.diagonal;
  return square<margin?2:square==margin;
}
int test(const Ray &u,const Ray &v,std::array<uint16_t,2>& proof){
 const auto S=4LL*u.mass*v.mass;int ok=0;
 for(const int i:u.first)for(const int j:v.first){const int k=compatibility(u.choices[i],v.choices[j],S);if(k==2){proof={(uint16_t)u.choices[i].code,(uint16_t)v.choices[j].code};return 2;}ok=std::max(ok,k);}
 for(const Choice &a:u.choices)for(const Choice &b:v.choices){const int k=compatibility(a,b,S);if(k==2){proof={(uint16_t)a.code,(uint16_t)b.code};return 2;}ok=std::max(ok,k);}
 return ok;
}
void writePair(std::ostream& out, const std::array<uint16_t,2>& codes) {
  for (uint16_t code : codes) { out.put(char(code & 255)); out.put(char(code >> 8)); }
  assert(out);
}
int main(int argc,char**argv){
 if(argc<3)return 1;
 std::ifstream input(argv[1]);assert(input);int n,d;input>>n>>d;assert(d==12);
 for(int &j:neighborhood)input>>j;
 for(int i=0;i<12;++i)for(int j=0;j<12;++j)assert((neighborhood[i]>>j&1)==(neighborhood[j]>>i&1));
 std::vector<Ray> rays;for(int i=0;i<n;++i){Vec v;for(auto &z:v)input>>z;assert(input);rays.push_back(choices(v));}
 std::ofstream holes(argv[2]);assert(holes);
 const int lo=argc>3?std::stoi(argv[3]):0,hi=argc>4?std::min(n,std::stoi(argv[4])):n;
 std::ofstream cert;if(argc>5){cert.open(argv[5],std::ios::binary);assert(cert);}
 long long count=0,strict=0,weak=0,failed=0,balanced=0;
 for(int i=lo;i<hi;++i){for(int j=0;j<=i;++j){
   ++count;std::array<uint16_t,2> proof{65535,65535};
   if(rays[i].balanced&&rays[j].balanced){++balanced;if(cert.is_open())writePair(cert,proof);continue;}
   int r=test(rays[i],rays[j],proof);if(cert.is_open())writePair(cert,proof);if(r==2)++strict;else{holes<<i<<" "<<j<<" "<<r<<"\n";if(r)++weak;else ++failed;}
  }
  if(i%128==0){holes.flush();std::cerr<<i<<" "<<count<<" "<<strict<<" "<<weak<<" "<<failed<<"\n";}
 }
 std::cout<<"{\"first\":"<<lo<<",\"past\":"<<hi<<",\"pairs\":"<<count<<",\"strict_interiors\":"<<strict<<",\"balanced_hull\":"<<balanced<<",\"weak_only\":"<<weak<<",\"unpriced\":"<<failed<<"}\n";
}
