#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <limits>
#include <numeric>
#include <random>
#include <vector>

struct Box { int x, y, w, h; };
struct Tile { int k; Box box; };
struct Plan { std::vector<int> order, turn, mode; };
struct Layout { int height; double value; std::vector<Tile> tiles; };

bool inside(const Box &a, const Box &b) {
  return a.x >= b.x && a.y >= b.y &&
         a.x + a.w <= b.x + b.w && a.y + a.h <= b.y + b.h;
}
void occupy(std::vector<Box> &free, const Box &tile) {
  std::vector<Box> next;
  for (const Box &r : free) {
    if (tile.x + tile.w <= r.x || r.x + r.w <= tile.x ||
        tile.y + tile.h <= r.y || r.y + r.h <= tile.y) {
      next.push_back(r);
      continue;
    }
    if (tile.x > r.x) next.push_back({r.x,r.y,tile.x-r.x,r.h});
    if (tile.x+tile.w < r.x+r.w) next.push_back({tile.x+tile.w,r.y,r.x+r.w-tile.x-tile.w,r.h});
    if (tile.y > r.y) next.push_back({r.x,r.y,r.w,tile.y-r.y});
    if (tile.y+tile.h < r.y+r.h) next.push_back({r.x,tile.y+tile.h,r.w,r.y+r.h-tile.y-tile.h});
  }
  free.clear();
  for (size_t i=0;i<next.size();++i) {
    bool redundant=false;
    for (size_t j=0;j<next.size();++j) {
      if (i!=j && inside(next[i],next[j]) &&
          (j<i || !inside(next[j],next[i]))) { redundant=true; break; }
    }
    if (!redundant) free.push_back(next[i]);
  }
}
Layout place(const std::vector<int> &labels, const Plan &plan, int width, int baseline) {
  std::vector<Box> free{{0,0,width,baseline+350}};
  Layout out{0,0,{}};
  for (const int i : plan.order) {
    const int k=labels[i], w=k+plan.turn[i], h=k+1-plan.turn[i];
    Box selected{}; std::array<int,4> best{{1000000,0,0,0}};
    for (const Box &g : free) {
      if (w>g.w || h>g.h) continue;
      const int y=g.y, x=(plan.mode[i]&1)?g.x+g.w-w:g.x;
      const int top=std::max(out.height,y+h), shortLeft=std::min(g.w-w,g.h-h);
      const int waste=(g.w-w)*(g.h-h);
      std::array<int,4> score;
      if ((plan.mode[i]>>1)%3==0) score={top,y+h,shortLeft,x};
      else if ((plan.mode[i]>>1)%3==1) score={top,shortLeft,y+h,x};
      else score={top,waste,y+h,x};
      if (score<best) {best=score;selected={x,y,w,h};}
    }
    if (!selected.w) return {1000000,1000000.0,{}};
    out.height=std::max(out.height,selected.y+selected.h);
    out.tiles.push_back({k,selected});
    occupy(free,selected);
  }
  // All candidates place the same total area. Penalize the area extending
  // above the target height to distinguish layouts of equal bounding height.
  int excess=0;
  for (const auto &t:out.tiles) {
    const auto &b=t.box;
    excess+=b.w*std::max(0,b.y+b.h-std::max(b.y,baseline));
  }
  out.value=out.height+static_cast<double>(excess)/(8*width);
  return out;
}
void check(const Layout &out,const std::vector<int> &labels,int width) {
  std::vector<int> ids; std::vector<unsigned char> cells(width*out.height);
  for(const Tile &t:out.tiles) {
    const auto &r=t.box;
    if (r.x<0 || r.y<0 || r.x+r.w>width || r.y+r.h>out.height ||
        std::min(r.w,r.h)!=t.k || std::max(r.w,r.h)!=t.k+1) std::abort();
    ids.push_back(t.k);
    for(int y=r.y;y<r.y+r.h;y++)for(int x=r.x;x<r.x+r.w;x++) if(cells[y*width+x]++) std::abort();
  }
  auto expected=labels;std::sort(expected.begin(),expected.end());std::sort(ids.begin(),ids.end());
  if(ids!=expected||std::adjacent_find(ids.begin(),ids.end())!=ids.end())std::abort();
}
int main(int argc,char** argv) {
  if(argc!=3)return 2;
  const int rounds=std::stoi(argv[1]),seed=std::stoi(argv[2]);std::mt19937 gen(seed);
  int id,width,baseline,count;
  while(std::cin>>id>>width>>baseline>>count) {
    std::vector<int> labels(count);for(auto &k:labels)std::cin>>k;
    Plan best; Layout record{1000000,1000000.0,{}};
    auto uniform=[&](int n){return int(gen()%n);};
    for(int epoch=0;epoch<rounds;epoch++) {
      Plan trial; trial.order.resize(count);std::iota(trial.order.begin(),trial.order.end(),0);
      trial.turn.resize(count);trial.mode.resize(count);
      if(epoch && epoch%4)trial=best;
      else {
        std::shuffle(trial.order.begin(),trial.order.end(),gen);
        std::stable_sort(trial.order.begin(),trial.order.end(),[&](int a,int b){return labels[a]/12>labels[b]/12;});
        for(int i=0;i<count;i++){trial.turn[i]=uniform(2);trial.mode[i]=uniform(6);}
      }
      Layout current=place(labels,trial,width,baseline);
      for(int it=0;it<1500;it++) {
        Plan next=trial;const int a=uniform(count),b=uniform(count),method=uniform(5);
        if(method==0)next.turn[a]^=1;
        else if(method==1)next.mode[a]=uniform(6);
        else if(method==2){int item=next.order[a];next.order.erase(next.order.begin()+a);next.order.insert(next.order.begin()+b,item);}
        else std::swap(next.order[a],next.order[b]);
        Layout loc=place(labels,next,width,baseline);
        if(loc.value<record.value){record=loc;best=next;if(record.height<=baseline)break;}
        const double temperature=0.08+3.0*(1500-it)/1500.0;
        if(loc.value<=current.value||std::generate_canonical<double,32>(gen)<std::exp((current.value-loc.value)/temperature)) {
          trial=std::move(next);current=std::move(loc);
        }
      }
      if(record.height<=baseline)break;
    }
    check(record,labels,width);
    std::cout<<"{\"band\":"<<id<<",\"height\":"<<record.height<<",\"tiles\":[";
    bool first=true;
    for(const Tile &t:record.tiles){const auto&r=t.box;if(!first)std::cout<<",";first=false;
      std::cout<<"["<<t.k<<","<<r.x<<","<<r.y<<","<<r.w<<","<<r.h<<"]";}
    std::cout<<"]}"<<std::endl;
  }
}
