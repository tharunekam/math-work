#include <algorithm>
#include <array>
#include <bit>
#include <bitset>
#include <cstdint>
#include <iostream>
#include <random>
#include <string>
#include <tuple>
#include <unordered_map>
#include <unordered_set>
#include <vector>

using Mask = std::uint64_t;
#ifndef BOARD_SIDE
#define BOARD_SIDE 518
#endif
constexpr int side = BOARD_SIDE;
using Sums = std::bitset<side+1>;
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
  std::array<int,side+1> classAt{},ends{};
  std::array<std::uint64_t,(side+64)/64> active{};
  std::array<int,side> columns{};
  std::unordered_set<std::string> dead;
  unsigned half;
  Mask lowMask;
  std::array<unsigned,2> recorded{};
  std::array<std::unordered_map<std::uint64_t,Sums>,2> widthCache;
  std::uint64_t limit,rootBegin,rootEnd,nodes=0,roots=0,profiles=0,geometry=0,cacheHits=0;
  unsigned maxPlaced=0;
  int bestEventHeight=-1,bestPhysicalArea=0;
  std::vector<Pose> bestPhysical;
  bool prefixCapped=false;
  std::uint64_t prefixNodes=0;
  bool probePartials=false,hybridGeometry=false,finishCapped=false;
  std::uint64_t finishNodes=0,finishAttempts=0,finishCutoffs=0;
  std::uint64_t probeLimit=~std::uint64_t{0},probeCalls=0,probeNodes=0;
  std::int64_t lastComplete=-1,interrupted=-1;
  bool capped=false,rangeEnd=false,found=false;

  EventPacking(std::vector<Panel> input,std::uint64_t maxNodes,std::uint64_t begin,std::uint64_t end)
      : panels(std::move(input)),limit(maxNodes),rootBegin(begin),rootEnd(end) {
    std::sort(panels.begin(),panels.end(),[](auto a,auto b){
      return std::tuple(-a.shortSide,-a.longSide,a.id)<std::tuple(-b.shortSide,-b.longSide,b.id);
    });
    half=panels.size()/2;lowMask=(Mask{1}<<half)-1;
    for(unsigned p=0;p<2;p++){
      const unsigned count=p?panels.size()-half:half;
      recorded[p]=panels.size()<=28?count:std::min(count,11u);
    }
    thresholds.push_back(0);for(const auto &p:panels){thresholds.push_back(p.shortSide);thresholds.push_back(p.longSide);}
    std::sort(thresholds.begin(),thresholds.end());
    thresholds.erase(std::unique(thresholds.begin(),thresholds.end()),thresholds.end());
    for(int h=0;h<=side;h++)classAt[h]=std::upper_bound(thresholds.begin(),thresholds.end(),h)-thresholds.begin()-1;
    for(int bound:thresholds){
      Tables t;
      for(int part=0;part<2;part++){
        const unsigned first=part?half:0,count=recorded[part];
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
  Sums blockSums(Mask m,int level,unsigned part) {
    const auto& base=part?tables[level].high:tables[level].low;
    const unsigned bits=recorded[part],first=part?half:0;
    const Mask prefix=(Mask{1}<<bits)-1;
    const auto& seed=base[m&prefix];
    if(!(m&~prefix))return seed;
    const std::uint64_t key=(std::uint64_t(level)<<32)|m;
    auto& memo=widthCache[part];
    const auto cached=memo.find(key);
    if(cached!=memo.end())return cached->second;
    Sums values=seed;
    const int bound=thresholds[level];
    for(Mask suffix=m&~prefix;suffix;suffix&=suffix-1){
      const unsigned index=first+std::countr_zero(suffix);
      const auto& p=panels[index];
      const Sums previous=values;
      if(p.longSide<=bound)values|=part?(previous>>p.shortSide):(previous<<p.shortSide);
      if(index!=0 && p.shortSide<=bound && p.shortSide!=p.longSide)
        values|=part?(previous>>p.longSide):(previous<<p.longSide);
    }
    if(memo.size()<80000)memo.emplace(key,values);
    return values;
  }
  bool possible(Mask m,int width,int bound) {
    const int level=classAt[bound];
    if(panels.size()<=28){
      const auto& t=tables[level];
      return (t.low[m&lowMask]&(t.high[m>>half]>>(side-width))).any();
    }
    const auto left=blockSums(m&lowMask,level,0);
    const auto right=blockSums(m>>half,level,1);
    return (left&(right>>(side-width))).any();
  }
  void changeEnd(int y,int d){
    const bool old=ends[y]!=0;ends[y]+=d;
    if(old!=(ends[y]!=0))active[y/64]^=std::uint64_t{1}<<(y%64);
  }
  bool recover(Mask remain){
    if(geometry>=probeLimit)return false;
    geometry++;
    if(!remain)return true;
    int x=std::min_element(columns.begin(),columns.end())-columns.begin(),y=columns[x],end=x+1;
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
  bool finishSkyline(Mask rem,std::uint64_t atMost){
    if(finishNodes>=atMost){finishCapped=true;return false;}
    finishNodes++;
    if(!rem)return std::all_of(columns.begin(),columns.end(),[](int c){return c==side;});
    const int minRow=*std::min_element(columns.begin(),columns.end());
    if(minRow>=side)return false;
    int x=-1,y=-1,end=-1,best=100000;
    for(int j=0;j<side;){
      const int h0=columns[j];int stop=j+1;while(stop<side&&columns[stop]==h0)stop++;
      if(h0<side&&(j==0||columns[j-1]>h0)&&(stop==side||columns[stop]>h0)){
        const int gap=stop-j;
        if(!possible(rem,gap,side-h0))return false;
        int options=0;
        for(Mask v=rem;v;v&=v-1){
          const unsigned i=std::countr_zero(v);const auto& p=panels[i];
          for(int turn=0;turn<1+(i!=0&&p.shortSide!=p.longSide);turn++){
            const int w=turn?p.longSide:p.shortSide,h=turn?p.shortSide:p.longSide;
            if(w>gap||h0+h>side||(i==0&&(2*j+w>side||2*h0+h>side)))continue;
            if(w<gap&&!possible(rem^(Mask{1}<<i),gap-w,side-h0))continue;
            options++;
          }
        }
        if(!options)return false;
        if(options<best){best=options;x=j;y=h0;end=stop;}
      }
      j=stop;
    }
    if(x<0)return false;
    // At a row of height z each free horizontal component must be a sum of
    // remaining panel widths. No future tile may cross an already filled cell.
    std::vector<int> critical;
    for(int j=0;j<side;j++)if(columns[j]<side&&(j==0||columns[j]!=columns[j-1]))critical.push_back(columns[j]);
    std::sort(critical.begin(),critical.end());critical.erase(std::unique(critical.begin(),critical.end()),critical.end());
    for(int z:critical){
      int from=-1;
      for(int j=0;j<=side;j++){
        if(j<side&&columns[j]<=z){if(from<0)from=j;}
        else if(from>=0){if(!possible(rem,j-from,side-minRow))return false;from=-1;}
      }
    }
    for(Mask bits=rem;bits&&!finishCapped;bits&=bits-1){
      const unsigned i=std::countr_zero(bits);const auto& p=panels[i];
      for(int turn=0;turn<1+(i!=0&&p.shortSide!=p.longSide);turn++){
        const int w=turn?p.longSide:p.shortSide,h=turn?p.shortSide:p.longSide;
        if(x+w>end||y+h>side||(i==0&&(2*x+w>side||2*y+h>side)))continue;
        const auto left=rem^(Mask{1}<<i);
        if(w<end-x&&!possible(left,end-x-w,side-y))continue;
        std::fill(columns.begin()+x,columns.begin()+x+w,y+h);layout.push_back({int(i),x,y,w,h});
        if(finishSkyline(left,atMost))return true;
        layout.pop_back();std::fill(columns.begin()+x,columns.begin()+x+w,y);
        if(finishCapped)break;
      }
    }
    return false;
  }
  bool completePrefix(Mask remainingSlots,Mask freeRaw,int cut,std::uint64_t budget){
    if(prefixNodes+finishNodes>=budget){prefixCapped=true;return false;}
    prefixNodes++;
    if(!remainingSlots){
      if(*std::min_element(columns.begin(),columns.end())<=cut)return false;
      finishCapped=false;const bool solved=finishSkyline(freeRaw,budget-prefixNodes);
      if(finishCapped)prefixCapped=true;
      return solved;
    }
    int bx=-1,by=-1,optionCount=10000;
    Mask bestChoices=0;
    for(int x=0;x<side;){
      const int y=columns[x];int end=x+1;
      while(end<side&&columns[end]==y)end++;
      if(y<=cut&&(x==0||columns[x-1]>y)&&(end==side||columns[end]>y)){
        const int gap=end-x;
        Mask same=0;Sums widths;widths.set(0);
        for(Mask m=remainingSlots;m;m&=m-1){
          const unsigned j=std::countr_zero(m);const auto& p=trace[j];
          if(p.y==y){same|=Mask{1}<<j;widths|=widths<<p.width;}
        }
        if(!widths[gap])return false;
        Mask choices=0;
        for(Mask m=same;m;m&=m-1){
          const unsigned j=std::countr_zero(m);const auto& p=trace[j];
          if(p.width>gap||(p.index==0&&2*x+p.width>side))continue;
          if(p.width<gap){
            Sums left;left.set(0);
            for(Mask other=same^(Mask{1}<<j);other;other&=other-1)left|=left<<trace[std::countr_zero(other)].width;
            if(!left[gap-p.width])continue;
          }
          choices|=Mask{1}<<j;
        }
        const int count=std::popcount(choices);
        if(!count)return false;
        if(count<optionCount){bx=x;by=y;bestChoices=choices;optionCount=count;}
      }
      x=end;
    }
    if(bx<0)return false;
    for(Mask m=bestChoices;m&&!prefixCapped;m&=m-1){
      const unsigned j=std::countr_zero(m);const auto& p=trace[j];
      std::fill(columns.begin()+bx,columns.begin()+bx+p.width,by+p.height);
      layout.push_back({p.index,bx,by,p.width,p.height});
      if(completePrefix(remainingSlots^(Mask{1}<<j),freeRaw,cut,budget))return true;
      layout.pop_back();std::fill(columns.begin()+bx,columns.begin()+bx+p.width,by);
    }
    return false;
  }

  void probe(int y,Mask rem){
    const bool newHeight=y>bestEventHeight;
    bestEventHeight=std::max(y,bestEventHeight);
    if(!probePartials||(!newHeight&&nodes%193))return;
    int area=0;for(auto p:trace)area+=p.width*p.height;
    if(area<=bestPhysicalArea&&(!hybridGeometry||area*5<2*side*side||trace.size()<18))return;
    const auto saved=geometry;probeLimit=geometry+2500;probeCalls++;
    if(recover((Mask{1}<<trace.size())-1)){
      if(area>bestPhysicalArea){bestPhysical=layout;bestPhysicalArea=area;}
      if(hybridGeometry&&area*4>=side*side&&trace.size()>=15){
        finishAttempts++;finishCapped=false;
        if(finishSkyline(rem,finishNodes+30000)){found=true;}
        if(finishCapped)finishCutoffs++;
      }
    }
    probeNodes+=geometry-saved;geometry=saved;probeLimit=~std::uint64_t{0};
    if(!found){layout.clear();columns.fill(0);}
  }
  void event(int y,Mask rem){
    probe(y,rem);if(found)return;
    maxPlaced=std::max(maxPlaced,unsigned(trace.size()));
    if(nodes++>=limit){capped=true;return;}
    int level=side,released=0;
    std::string key(reinterpret_cast<const char*>(&rem),sizeof rem);
    for(int block=(y+1)/64;block<static_cast<int>(active.size());block++){
      std::uint64_t bits=active[block];
      if(block==(y+1)/64)bits&=~std::uint64_t{0}<<((y+1)%64);
      for(;bits;bits&=bits-1){
        const int z=64*block+std::countr_zero(bits);
        if(z==side)break;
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

using BigCount = unsigned __int128;
std::string decimal(BigCount value){
  std::string s;
  do{s.push_back(char('0'+value%10));value/=10;}while(value);
  std::reverse(s.begin(),s.end());return s;
}
BigCount gcdCount(BigCount a,BigCount b){
  while(b){const auto r=a%b;a=b;b=r;}return a;
}
struct RankedBoundaries {
  EventPacking& search;
  std::vector<std::array<BigCount,side+1>> suffix;
  explicit RankedBoundaries(EventPacking& s) : search(s),suffix(s.panels.size()+1) {
    suffix.back()[0]=1;
    for(int i=int(s.panels.size())-1;i>=0;i--){
      const auto& p=s.panels[i];suffix[i]=suffix[i+1];
      for(int w=1;w<=side;w++){
        if(p.shortSide<=w)suffix[i][w]+=suffix[i+1][w-p.shortSide];
        if(i!=0&&p.shortSide!=p.longSide&&p.longSide<=w)suffix[i][w]+=suffix[i+1][w-p.longSide];
      }
    }
  }
  BigCount count()const{return suffix[0][side];}
  Mask select(BigCount rank){
    if(rank>=count())throw std::runtime_error("boundary ordinal out of range");
    Mask rem=(Mask{1}<<search.panels.size())-1;int gap=side;
    for(unsigned i=0;i<search.panels.size()&&gap;i++){
      const auto& p=search.panels[i];
      for(int turn=0;turn<1+(i!=0&&p.shortSide!=p.longSide);turn++){
        const int w=turn?p.longSide:p.shortSide,h=turn?p.shortSide:p.longSide;
        if(w>gap)continue;
        const BigCount block=suffix[i+1][gap-w];
        if(rank>=block){rank-=block;continue;}
        search.changeEnd(h,w);search.trace.push_back({int(i),0,w,h});
        rem^=Mask{1}<<i;gap-=w;break;
      }
    }
    if(gap||rank)throw std::runtime_error("boundary decoding mismatch");
    return rem;
  }
  void undo(){
    for(auto& s:search.trace)search.changeEnd(s.height,-s.width);
    search.trace.clear();
  }
  BigCount rank(const std::vector<Slot>& slots) const{
    BigCount r=0;int gap=side;size_t j=0;
    for(unsigned i=0;i<search.panels.size()&&gap;i++){
      const auto& p=search.panels[i];
      for(int turn=0;turn<1+(i!=0&&p.shortSide!=p.longSide);turn++){
        const int w=turn?p.longSide:p.shortSide,h=turn?p.shortSide:p.longSide;
        if(w>gap)continue;
        if(j<slots.size()&&slots[j].index==int(i)&&slots[j].width==w&&slots[j].height==h){
          j++;gap-=w;break;
        }
        r+=suffix[i+1][gap-w];
      }
    }
    if(j!=slots.size()||gap)throw std::runtime_error("illegal first row");
    return r;
  }
};
void sampledEvents(EventPacking& s,int id,std::uint64_t desired,std::uint64_t perBoundary,std::uint64_t seed,std::uint64_t skip){
  s.probePartials=true;
  RankedBoundaries ranks(s);
  const BigCount total=ranks.count();std::cout<<"case "<<id<<" fullFirstRows="<<decimal(total);
  if(total==0){std::cout<<" complete-no-first-row\n";return;}
  std::mt19937_64 gen(seed);const auto randBig=[&](){const auto hi=gen();const auto lo=gen();return (BigCount(hi)<<64)|lo;};
  const BigCount start=randBig()%total;BigCount stride=randBig()%total;
  while(gcdCount(stride,total)!=1)stride=(stride+1)%total;
  auto shift=stride,offset=BigCount{0};
  for(auto k=skip;k;k>>=1){if(k&1)offset=(offset+shift)%total;shift=(shift+shift)%total;}
  BigCount index=(start+offset)%total;
  std::uint64_t trials=0,cut=0;std::vector<std::uint64_t> cappedOrdinals;
  for(;trials<desired&&BigCount(trials)<total&&!s.found;trials++){
    const auto rem=ranks.select(index);
    if(ranks.rank(s.trace)!=index)throw std::runtime_error("rank inverse");
    s.capped=false;s.limit=s.nodes+perBoundary;s.event(0,rem);
    if(s.capped){cut++;cappedOrdinals.push_back(trials+skip);}
    ranks.undo();index=(index+stride)%total;
  }
  std::cout<<" start="<<decimal(start)<<" stride="<<decimal(stride)<<" skip="<<skip<<" sampled="<<trials
           <<" exhausted="<<(trials-cut-(s.found?1:0))<<" capped="<<cut<<" nodes="<<s.nodes<<" profiles="<<s.profiles
           <<" geometry="<<s.geometry<<" bestEventHeight="<<s.bestEventHeight<<" deepest="<<s.maxPlaced<<" cache="<<s.cacheHits<<" budget="<<perBoundary;
  std::cout<<" probeCalls="<<s.probeCalls<<" probeNodes="<<s.probeNodes<<" finishAttempts="<<s.finishAttempts<<" finishNodes="<<s.finishNodes<<" finishCutoffs="<<s.finishCutoffs<<" partialArea="<<s.bestPhysicalArea<<" poses=";
  for(auto p:s.bestPhysical)std::cout<<std::hex<<s.panels[p.index].id<<std::dec<<","<<p.x<<","<<p.y<<","<<p.width<<","<<p.height<<";";
  if(!cappedOrdinals.empty()){std::cout<<" cappedSamples=";for(auto x:cappedOrdinals)std::cout<<x<<",";}
  if(s.found){std::cout<<" witness";for(auto p:s.layout)std::cout<<" "<<std::hex<<s.panels[p.index].id<<std::dec<<","<<p.x<<","<<p.y<<","<<p.width<<","<<p.height;}
  std::cout<<"\n";
}

int checkWidthOracle(){
  std::mt19937_64 gen(101314229);
  std::uint64_t checks=0;
  for(const int n:{1,22,28,29,32,33,40,49,50,56,60}){
    std::vector<Panel> ps;
    for(int i=0;i<n;i++){
      const int a=1+gen()%std::min(side,143), b=a+gen()%(side-a+1);
      ps.push_back({Mask{1}<<i,a,b});
    }
    EventPacking solver(ps,1,0,1);
    for(int test=0;test<128;test++){
      const Mask subset=gen()&((Mask{1}<<n)-1);
      const int bound=test%4==0?side:test%4==1?solver.panels[gen()%n].shortSide:gen()%(side+1);
      std::array<bool,side+1> sums{};
      sums[0]=true;
      for(int i=0;i<n;i++)if(subset&(Mask{1}<<i)){
        auto next=sums;
        const auto& p=solver.panels[i];
        for(int v=0;v<=side;v++)if(sums[v]){
          if(p.longSide<=bound&&v+p.shortSide<=side)next[v+p.shortSide]=true;
          if(i!=0&&p.shortSide<=bound&&v+p.longSide<=side)next[v+p.longSide]=true;
        }
        sums=next;
      }
      for(int w=0;w<=side;w++){
        if(solver.possible(subset,w,bound)!=sums[w]){
          std::cerr<<"width mismatch n/bound/width "<<n<<" "<<bound<<" "<<w<<"\n";return 1;
        }
        checks++;
      }
    }
  }
  std::cout<<"exact independent subset-width checks "<<checks<<" for orders 1..60\n";
  return 0;
}

int replayBoard(){
  int n;if(!(std::cin>>n)||n<1||n>60)return 2;
  std::vector<Pose> places;
  std::vector<Panel> pieces;
  for(int i=0;i<n;i++){
    Pose p{i,0,0,0,0};std::cin>>p.x>>p.y>>p.width>>p.height;
    if(!std::cin||p.width<1||p.height<1||p.x<0||p.y<0||p.x+p.width>side||p.y+p.height>side)return 2;
    pieces.push_back({Mask{1}<<i,std::min(p.width,p.height),std::max(p.width,p.height)});
    places.push_back(p);
  }
  EventPacking s(pieces,1,0,1);
  const unsigned named=std::countr_zero(s.panels[0].id);
  if(places[named].width>places[named].height)for(auto& p:places){std::swap(p.x,p.y);std::swap(p.width,p.height);}
  if(2*places[named].x+places[named].width>side)for(auto& p:places)p.x=side-p.x-p.width;
  if(2*places[named].y+places[named].height>side)for(auto& p:places)p.y=side-p.y-p.height;
  std::vector<unsigned char> grid(side*side);
  for(int index=0;index<n;index++){
    auto& p=places[std::countr_zero(s.panels[index].id)];p.index=index;
    for(int y=p.y;y<p.y+p.height;y++)for(int x=p.x;x<p.x+p.width;x++)if(++grid[y*side+x]!=1)return 3;
  }
  if(!std::all_of(grid.begin(),grid.end(),[](auto x){return x==1;}))return 3;
  std::sort(places.begin(),places.end(),[](const auto&a,const auto&b){return std::pair(a.y,a.index)<std::pair(b.y,b.index);});
  RankedBoundaries ranks(s);std::vector<Slot> realFirst;
  for(const auto& p:places)if(p.y==0)realFirst.push_back({p.index,0,p.width,p.height});
  const BigCount physicalRank=ranks.rank(realFirst);ranks.select(physicalRank);
  if(s.trace.size()!=realFirst.size())return 7;
  for(size_t i=0;i<s.trace.size();i++)if(s.trace[i].index!=realFirst[i].index||s.trace[i].width!=realFirst[i].width||s.trace[i].height!=realFirst[i].height)return 7;
  ranks.undo();
  std::cout<<"physical first boundary rank="<<decimal(physicalRank)<<" of "<<decimal(ranks.count())<<"\n";
  Mask remaining=(Mask{1}<<n)-1;
  int calls=0,events=0;
  for(size_t i=0;i<places.size();){
    const int y=places[i].y;
    int released=y==0?side:s.ends[y];
    while(i<places.size()&&places[i].y==y){
      const auto p=places[i++];
      if(!s.possible(remaining&(~Mask{0}<<p.index),released,side-y))return 4;
      calls++;
      released-=p.width;remaining^=Mask{1}<<p.index;
      s.changeEnd(y+p.height,p.width);s.trace.push_back({p.index,y,p.width,p.height});
    }
    if(released!=0)return 4;
    int level=side,sum=0;
    for(int j=y+1;j<side;j++)if(s.ends[j]){
      level=std::min(level,j);sum+=s.ends[j];
      if(!s.possible(remaining,sum,side-level))return 5;
      calls++;
    }
    events++;
  }
  if(remaining||!s.recover((Mask{1}<<n)-1))return 6;
  for(int leave:{6,12,18}){
    if(n<=leave)continue;
    const int cut=places[n-leave].y;
    Mask free=(Mask{1}<<n)-1;s.columns.fill(0);s.layout.clear();int fixed=0;
    for(const auto& p:places)if(p.y<cut){
      std::fill(s.columns.begin()+p.x,s.columns.begin()+p.x+p.width,p.y+p.height);
      s.layout.push_back(p);free^=Mask{1}<<p.index;fixed++;
    }
    s.finishCapped=false;const auto before=s.finishNodes;
    if(!s.finishSkyline(free,before+2000000)){std::cerr<<"completion failed at cut "<<cut<<" fixed "<<fixed<<" remaining "<<n-fixed<<" visited "<<s.finishNodes-before<<" capped "<<s.finishCapped<<"\n";return 8;}
    std::cout<<"unrestricted completion from fixed lower rows="<<cut<<" fixed="<<fixed<<" free="<<n-fixed<<" completeNodes="<<s.finishNodes-before<<"\n";
  }
  std::cout<<"physical board "<<side<<"x"<<side<<" panels="<<n<<" cells="<<grid.size()
           <<" eventLevels="<<events<<" validWidthPrunes="<<calls<<" recovered2DNodes="<<s.geometry<<"\n";
  return 0;
}

void readFixedPrefix(EventPacking& s,int id,std::uint64_t budget){
  const unsigned n=s.panels.size();int g;std::cin>>g;
  if(!std::cin||g<1||g>int(n))throw std::runtime_error("prefix size");
  Mask freeRaw=(Mask{1}<<n)-1;int cut=-1;std::array<int,side+1> covered{};
  for(int j=0;j<g;j++){
    Mask label;int y,w;std::cin>>std::hex>>label>>std::dec>>y>>w;
    const auto it=std::find_if(s.panels.begin(),s.panels.end(),[&](auto p){return p.id==label;});
    if(it==s.panels.end())throw std::runtime_error("unknown panel in prefix");
    const unsigned i=it-s.panels.begin();
    if(!(freeRaw&(Mask{1}<<i))||!std::cin||(w!=it->shortSide&&w!=it->longSide))throw std::runtime_error("repeated panel or illegal width");
    const int h=it->shortSide+it->longSide-w;
    if(y<0||y+h>side||(i==0&&(w!=it->shortSide||2*y+h>side)))throw std::runtime_error("out-of-bounds prefix");
    freeRaw^=Mask{1}<<i;s.trace.push_back({int(i),y,w,h});cut=std::max(cut,y);
    for(int r=y;r<y+h;r++)covered[r]+=w;
  }
  if(!std::all_of(covered.begin(),covered.begin()+cut+1,[](int value){return value==side;}))throw std::runtime_error("incomplete vertical projection of the lower strip");
  bool witness=s.completePrefix((Mask{1}<<g)-1,freeRaw,cut,budget);
  std::cout<<"prefix "<<id<<" fixedStarts="<<g<<" free="<<(n-g)<<" lastStart="<<cut
           <<" result="<<(witness?"witness":s.prefixCapped?"partial":"exhausted")
           <<" prefixNodes="<<s.prefixNodes<<" freeNodes="<<s.finishNodes;
  if(witness)for(auto p:s.layout)std::cout<<" "<<std::hex<<s.panels[p.index].id<<std::dec<<","<<p.x<<","<<p.y<<","<<p.width<<","<<p.height;
  std::cout<<"\n";
}
int main(int argc,char**argv){
  if(argc==2&&std::string(argv[1])=="--replay")return replayBoard();
  if(argc==2&&std::string(argv[1])=="--check-widths")return checkWidthOracle();
  const bool fixed=argc==3&&std::string(argv[1])=="--prefix";
  const bool hybrid=argc>=2&&std::string(argv[1])=="--hybrid";
  const bool sample=hybrid||(argc>=2&&std::string(argv[1])=="--sample");
  if(sample?(argc!=6):(argc<2||argc>4))return 2;
  const auto limit=sample||fixed?1ULL:std::stoull(argv[1]),begin=!sample&&!fixed&&argc>=3?std::stoull(argv[2]):0ULL,end=!sample&&!fixed&&argc>=4?std::stoull(argv[3]):~0ULL;
  int id,n;while(std::cin>>id>>n){
    if(n<1||n>60||begin>end)return 2;
    std::vector<Panel> pieces;std::uint64_t used=0;int area=0;
    for(int i=0;i<n;i++){
      Panel p{};std::cin>>std::hex>>p.id>>std::dec>>p.shortSide>>p.longSide;
      if(!std::cin||!p.id||(p.id&used)||p.shortSide<1||p.longSide<1||std::max(p.shortSide,p.longSide)>side)return 2;
      used|=p.id;if(p.shortSide>p.longSide)std::swap(p.shortSide,p.longSide);
      area+=p.shortSide*p.longSide;pieces.push_back(p);
    }
    if(area!=side*side)return 2;
    EventPacking s(pieces,limit,begin,end);
    if(fixed){readFixedPrefix(s,id,std::stoull(argv[2]));continue;}
    if(sample){s.hybridGeometry=hybrid;sampledEvents(s,id,std::stoull(argv[2]),std::stoull(argv[3]),std::stoull(argv[4]),std::stoull(argv[5]));continue;}
    s.fill(0,side,(Mask{1}<<n)-1,0);
    std::cout<<id<<" "<<s.nodes<<" "<<(s.found?"witness":s.capped?"partial":s.rangeEnd||begin?"range-exhausted":"exhausted");
    if(s.found)for(const auto &p:s.layout)std::cout<<" "<<std::hex<<s.panels[p.index].id<<std::dec<<","<<p.x<<","<<p.y<<","<<p.width<<","<<p.height;
    std::cout<<" roots="<<s.roots<<" last="<<s.lastComplete<<" interrupted="<<s.interrupted
             <<" profiles="<<s.profiles<<" geometry="<<s.geometry<<" cache="<<s.cacheHits<<"\n";
  }
}
