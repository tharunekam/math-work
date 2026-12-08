// Four doubled digits. Screen all supports by physical incidences and leading
// projections at a conjugation-stable F25 place.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

using Mask = std::uint32_t;
using Counts = std::array<int,5>;
using Transform = std::array<Mask,25>;
constexpr Mask endMask = Mask{1} << 25;
int mod5(int a) { return (a%5+5)%5; }
int pack(int x,int y) { return mod5(x)+5*mod5(y); }
int difference(int a,int b) { return pack(a%5-b%5,a/5-b/5); }
int dot(int a,int b) { return mod5((a%5)*(b%5) + 2*(a/5)*(b/5)); }
int bank(int a,int b) { const int d=difference(a,b); return dot(d,d); }

std::vector<Transform> group() {
  std::vector<Transform> result;
  for (int shift=0; shift<25; ++shift) for (int scale=1; scale<25; ++scale)
    for (int sign : {-1,1}) {
      Transform p;
      for (int i=0; i<25; ++i) {
        const int x=i%5,y=sign*(i/5),u=scale%5,v=scale/5;
        p[i] = Mask{1} << pack(shift%5+x*u-2*y*v,shift/5+x*v+y*u);
      }
      result.push_back(p);
    }
  return result;
}

struct Geometry {
  std::array<std::vector<int>,2> directions;
  int norms[25][25]{};
  Geometry() {
    for (int i=0; i<25; ++i) for (int j=0; j<25; ++j) norms[i][j]=bank(i,j);
    for (int i=1; i<25; ++i) {
      const int h=norms[i][0], opposite=difference(0,i);
      if (i<opposite && (h==1 || h==2)) directions[h-1].push_back(i);
    }
    if (directions[0].size()!=3 || directions[1].size()!=3) throw std::logic_error("orientation count");
  }
};

struct Evidence {
  long long supports=0,orbits=0,placements=0,quotaPass=0,bisectorPass=0,projectedPass=0,jointPass=0;
  int maxQuota=0;
  std::array<long long,625> remaining{};
};

int required(int s) {
  if (s==7) return 0;
  if (s<=8) return 4;
  if (s<=10) return 5;
  if (s<=12) return 6;
  if (s<=14) return 7;
  if (s==15) return 8;
  return 9;
}

void inspect(const std::vector<int>& sites,const Geometry& g,Evidence& record,bool dump) {
  const int s=sites.size(), threshold=s+5;
  Counts base{};
  int degree[25][5]{}, projections[25][2][3][5]{};
  for (int a : sites) for (int b : sites) if (a!=b) {
    const int h=g.norms[a][b], d=difference(b,a);
    ++degree[a][h];
    if (a<b) ++base[h];
    for (int f=0; f<2; ++f) for (int k=0; k<3; ++k) {
      const int p=dot(d,g.directions[f][k]), m=std::min(p,5-p);
      if (m) projections[a][f][k][h] |= 1 << (m-1);
    }
  }
  for (int i=0;i<s;i++) for (int j=0;j<i;j++)
    for (int k=0;k<j;k++) for (int l=0;l<k;l++) {
      ++record.placements;
      const std::array<int,4> t={sites[i],sites[j],sites[k],sites[l]};
      Counts weight=base, quota{};
      for (int a:t) for (int h=1;h<=4;h++) weight[h]+=degree[a][h];
      for (int a:t) for (int b:t) if (a<b) ++weight[g.norms[a][b]];
      int sum=0;
      bool permitted=true;
      for (int h=1;h<=4;h++) {
        quota[h]=weight[h]/threshold;
        sum+=quota[h];
        if (base[h] && !quota[h]) permitted=false;
      }
      record.maxQuota=std::max(record.maxQuota,sum);
      if (!permitted || sum<required(s)) continue;
      ++record.quotaPass;
      int collapsed=0;
      for (int a:t) for (int b:t) if (a<b) {
        const int h=g.norms[a][b];
        if (quota[h]==1) permitted=false;
        if (quota[h]<=2) collapsed |= 1 << h;
      }
      if (!permitted) continue;
      for (int a:t) {
        int axis=0;
        for (int b:sites) if (a!=b && quota[g.norms[a][b]]==1) {
          const int d=difference(b,a);
          if (!axis) axis=d;
          else if (mod5((axis%5)*(d/5)-(axis/5)*(d%5))) permitted=false;
        }
      }
      if (!permitted) continue;
      ++record.bisectorPass;
      bool passedProjection=false, passedJoint=false;
      for (int f=0;f<2 && !passedJoint;f++) {
        std::array<int,4> picked{};
        auto select=[&](auto self,int index,Counts masks,bool pairs)->void {
          if (passedJoint) return;
          if (index==4) { passedProjection=true; passedJoint|=pairs; return; }
          const int a=t[index];
          for (int u=0;u<3;u++) {
            Counts next=masks;
            bool valid=true;
            for (int h=1;h<=4;h++) {
              next[h] |= projections[a][f][u][h];
              if (((quota[h]==1 || ((collapsed>>h)&1)) && next[h]) ||
                  (quota[h]==2 && next[h]==3)) valid=false;
            }
            if (!valid) continue;
            const int v=g.directions[f][u];
            bool compatible=pairs;
            for (int m=0;m<index && compatible;m++) {
              const int b=t[m],d=difference(b,a),p=dot(d,v),q=dot(d,picked[m]);
              const unsigned values=1u | (1u<<p) | (1u<<q) | (1u<<mod5(p+q));
              compatible=std::popcount(values)<=quota[g.norms[a][b]];
            }
            if (!compatible && passedProjection) continue;
            picked[index]=v; self(self,index+1,next,compatible);
          }
        };
        select(select,0,Counts{},true);
      }
      if (passedProjection) ++record.projectedPass;
      if (!passedJoint) continue;
      ++record.jointPass;
      if (dump) {
        Mask mask=0;
        for (int site:sites) mask|=Mask{1}<<site;
        std::cout<<"placement "<<mask;
        for (int site:t) std::cout<<' '<<site;
        for (int h=1;h<=4;h++) std::cout<<' '<<quota[h];
        std::cout<<'\n';
      }
      std::sort(quota.begin()+1,quota.end());
      int code=0;
      for (int h=1;h<=4;h++) code=5*code+(quota[h]-1);
      ++record.remaining.at(code);
    }
}

int main(int argc,char** argv) {
  const bool dump=argc==3 && std::string(argv[2])=="--placements";
  if (argc!=2 && !dump) throw std::invalid_argument("pass a support size and optionally --placements");
  const int size=std::atoi(argv[1]);
  if (size<7 || size>25) throw std::invalid_argument("support size out of range");
  const auto permutations=group(); const Geometry g;
  std::vector<bool> seen(endMask); Evidence r;
  for (Mask mask=(Mask{1}<<size)-1; mask<endMask;) {
    ++r.supports;
    if (!seen[mask]) {
      ++r.orbits;
      std::vector<int> sites;
      for (int i=0;i<25;i++) if ((mask>>i)&1) sites.push_back(i);
      for (const auto& p:permutations) {
        Mask image=0;
        for (int i:sites) image|=p[i];
        seen[image]=true;
      }
      inspect(sites,g,r,dump);
    }
    const Mask low=mask&-mask, next=mask+low;
    mask=next|(((mask^next)/low)>>2);
  }
  std::cout<<"{\"size\":"<<size<<",\"supports\":"<<r.supports<<",\"orbits\":"<<r.orbits
    <<",\"placements\":"<<r.placements<<",\"maximumTotalQuota\":"<<r.maxQuota
    <<",\"quotaPass\":"<<r.quotaPass<<",\"bisectorPass\":"<<r.bisectorPass
    <<",\"projectionPass\":"<<r.projectedPass<<",\"jointPass\":"<<r.jointPass
    <<",\"survivingBudgets\":{";
  bool first=true;
  for (int i=0;i<625;i++) if (r.remaining[i]) {
    if (!first) std::cout<<',';
    first=false;
    int v=i; std::string name;
    for (int k=0;k<4;k++) {name=char('1'+v%5)+name;v/=5;}
    std::cout<<'"'<<name<<"\":"<<r.remaining[i];
  }
  std::cout<<"}}\n";
}
