#include <algorithm>
#include <array>
#include <bit>
#include <bitset>
#include <cstdint>
#include <iostream>
#include <string>
#include <tuple>
#include <unordered_set>
#include <vector>

using Mask = std::uint32_t;
constexpr int maxSide = 518;
int side = 0;
using Sums = std::bitset<maxSide+1>;
struct Panel { std::uint64_t id; int shortSide, longSide; };
struct Slot { int index, y, width, height; };
struct Pose { int index, x, y, width, height; };

struct EventPacking {
  std::vector<Panel> panels;
  std::vector<Slot> trace;
  std::vector<Pose> layout;
  std::vector<int> thresholds;
  struct Tables { std::vector<Sums> low, high; };
  std::vector<Tables> tables;
  std::array<int,maxSide+1> classAt{},ends{};
  std::array<std::uint64_t,(maxSide+64)/64> active{};
  std::array<int,maxSide> columns{};
  std::unordered_set<std::string> dead;
  unsigned half;
  Mask lowMask;
  std::uint64_t limit,rootBegin,rootEnd,nodes=0,roots=0,profiles=0,geometry=0,cacheHits=0;
  std::int64_t lastComplete=-1,interrupted=-1;
  bool capped=false,rangeEnd=false,found=false;

  EventPacking(std::vector<Panel> input,std::uint64_t maxNodes,std::uint64_t begin,std::uint64_t end)
      : panels(std::move(input)),limit(maxNodes),rootBegin(begin),rootEnd(end) {
    std::sort(panels.begin(),panels.end(),[](auto a,auto b){
      return std::tuple(-a.shortSide,-a.longSide,a.id)<std::tuple(-b.shortSide,-b.longSide,b.id);
    });
    half=panels.size()/2;lowMask=(Mask{1}<<half)-1;
    thresholds.push_back(0);for(const auto &p:panels){thresholds.push_back(p.shortSide);thresholds.push_back(p.longSide);}
    std::sort(thresholds.begin(),thresholds.end());
    thresholds.erase(std::unique(thresholds.begin(),thresholds.end()),thresholds.end());
    for(int h=0;h<=side;h++)classAt[h]=std::upper_bound(thresholds.begin(),thresholds.end(),h)-thresholds.begin()-1;
    for(int bound:thresholds){
      Tables t;
      for(int part=0;part<2;part++){
        const unsigned first=part?half:0,count=part?panels.size()-half:half;
        auto &v=part?t.high:t.low;v.resize(Mask{1}<<count);v[0].set(part?side:0);
        for(Mask m=1;m<v.size();m++){
          const unsigned i=first+std::countr_zero(m);const auto &p=panels[i];
          const auto &previous=v[m&(m-1)];v[m]=previous;
          if(p.longSide<=bound)v[m]|=part?(previous>>p.shortSide):(previous<<p.shortSide);
          if(i!=0&&p.shortSide<=bound&&p.shortSide!=p.longSide)
            v[m]|=part?(previous>>p.longSide):(previous<<p.longSide);
        }
      }
      tables.push_back(std::move(t));
    }
  }
  bool possible(Mask m,int width,int bound) const{
    const auto &t=tables[classAt[bound]];
    return (t.low[m&lowMask]&(t.high[m>>half]>>(side-width))).any();
  }
  // In a column occupied at the current sweep row by a rectangle ending at
  // top, only not-yet-placed rectangles can cover the cells above top.
  bool fillsAbove(Mask remaining, int top) const {
    const int gap = side - top;
    const Mask others = remaining & ~Mask{1};
    if (possible(others, gap, side)) return true;
    return (remaining & Mask{1}) && panels[0].longSide <= gap &&
           possible(others, gap - panels[0].longSide, side);
  }
  void changeEnd(int y,int d){
    const bool old=ends[y]!=0;ends[y]+=d;
    if(old!=(ends[y]!=0))active[y/64]^=std::uint64_t{1}<<(y%64);
  }
  bool recover(Mask remain){
    geometry++;
    if(!remain)return true;
    int x=std::min_element(columns.begin(),columns.begin()+side)-columns.begin(),y=columns[x],end=x+1;
    while(end<side&&columns[end]==y)end++;
    for(Mask r=remain;r;r&=r-1){
      const unsigned j=std::countr_zero(r);const auto &s=trace[j];
      if(s.y!=y||x+s.width>end||(s.index==0&&2*x+s.width>side))continue;
      std::fill(columns.begin()+x,columns.begin()+x+s.width,y+s.height);
      layout.push_back({s.index,x,y,s.width,s.height});
      if(recover(remain^(Mask{1}<<j)))return true;
      layout.pop_back();std::fill(columns.begin()+x,columns.begin()+x+s.width,y);
    }
    return false;
  }
  void event(int y,Mask rem){
    if(nodes++>=limit){capped=true;return;}
    int level=side,released=0;
    std::string key(reinterpret_cast<const char*>(&rem),sizeof rem);
    for(int block=(y+1)/64;block<static_cast<int>(active.size());block++){
      std::uint64_t bits=active[block];
      if(block==(y+1)/64)bits&=~std::uint64_t{0}<<((y+1)%64);
      for(;bits;bits&=bits-1){
        const int z=64*block+std::countr_zero(bits);
        if(z==side)break;
        if(!fillsAbove(rem,z))return;
        if(level==side){
          level=z;if(!rem||panels[std::countr_zero(rem)].shortSide>side-level)return;
          if((rem&1u)&&panels[0].longSide>side-level)return;
        }
        released+=ends[z];
        if(!possible(rem,released,side-level))return;
        const std::uint16_t row=z,delta=ends[z];key.append(reinterpret_cast<const char*>(&row),sizeof row);
        key.append(reinterpret_cast<const char*>(&delta),sizeof delta);
      }
    }
    if(level==side){
      if(!rem&&ends[side]==side){profiles++;found=recover((Mask{1}<<trace.size())-1);}return;
    }
    if(dead.contains(key)){cacheHits++;return;}
    const auto before=profiles;fill(level,ends[level],rem,0);
    if(!found&&!capped&&profiles==before&&dead.size()<300000)dead.insert(std::move(key));
  }
  void fill(int y,int gap,Mask rem,unsigned from){
    if(found||capped||rangeEnd)return;
    if(!gap){
      if(y){event(y,rem);return;}
      const auto root=roots++;
      if(root<rootBegin)return;
      if(root>=rootEnd){rangeEnd=true;return;}
      event(0,rem);
      if(capped)interrupted=root;else if(!found)lastComplete=root;
      return;
    }
    const Mask later=rem&(~Mask{0}<<from);
    if(!later||!possible(later,gap,side-y))return;
    for(Mask v=later;v&&!found&&!capped&&!rangeEnd;v&=v-1){
      const auto i=std::countr_zero(v);const auto &p=panels[i];
      for(int turn=0;turn<1+(i!=0&&p.shortSide!=p.longSide);turn++){
        const int w=turn?p.longSide:p.shortSide,h=turn?p.shortSide:p.longSide;
        if(w>gap||y+h>side||(i==0&&2*y+h>side))continue;
        changeEnd(y+h,w);trace.push_back({i,y,w,h});fill(y,gap-w,rem^(Mask{1}<<i),i+1);
        trace.pop_back();changeEnd(y+h,-w);
        if(found||capped||rangeEnd)return;
      }
    }
  }
};

int main(int argc,char**argv){
  if(argc<2||argc>4)return 2;
  const auto limit=std::stoull(argv[1]),begin=argc>=3?std::stoull(argv[2]):0ULL,end=argc>=4?std::stoull(argv[3]):~0ULL;
  int id,n;while(std::cin>>id>>side>>n){
    if(side<1||side>maxSide)return 2;
    if(n<1||n>28||begin>end)return 2;
    std::vector<Panel> pieces;std::uint64_t used=0;int area=0;
    for(int i=0;i<n;i++){
      Panel p{};std::cin>>std::hex>>p.id>>std::dec>>p.shortSide>>p.longSide;
      if(!std::cin||!p.id||(p.id&used)||p.shortSide<1||p.longSide<1||std::max(p.shortSide,p.longSide)>side)return 2;
      used|=p.id;if(p.shortSide>p.longSide)std::swap(p.shortSide,p.longSide);
      area+=p.shortSide*p.longSide;pieces.push_back(p);
    }
    if(area!=side*side)return 2;
    EventPacking s(pieces,limit,begin,end);s.fill(0,side,(Mask{1}<<n)-1,0);
    std::cout<<id<<" "<<s.nodes<<" "<<(s.found?"witness":s.capped?"partial":s.rangeEnd||begin?"range-exhausted":"exhausted");
    if(s.found)for(const auto &p:s.layout)std::cout<<" "<<std::hex<<s.panels[p.index].id<<std::dec<<","<<p.x<<","<<p.y<<","<<p.width<<","<<p.height;
    std::cout<<" roots="<<s.roots<<" last="<<s.lastComplete<<" interrupted="<<s.interrupted
             <<" profiles="<<s.profiles<<" geometry="<<s.geometry<<" cache="<<s.cacheHits<<"\n";
  }
}
