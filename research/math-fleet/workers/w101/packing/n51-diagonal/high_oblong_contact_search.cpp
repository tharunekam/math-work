// Construct squares using an arbitrary subset of the distinct oblongs in [lo,hi].
// The skyline is stored as positive widths of maximal constant-height segments.
#include <algorithm>
#include <array>
#include <bitset>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <limits>
#include <vector>
using U = unsigned __int128;
using std::vector;
struct Segment {int w,y;};
struct Tile {int k,x,y,w,h;};
struct Search {
 int S,lo,hi,cutoff;
 std::uint64_t budget,nodes=0;
 bool limited=false;
 vector<vector<U>> areas;
 vector<Tile> path;
 const U one=1;
 Search(int side,int low,int high,std::uint64_t cap):S(side),lo(low),hi(high),budget(cap){
  cutoff=std::min({S*S/2,4*lo*(lo+1)/2,2750});areas.resize(cutoff+1);make_areas(lo,0,0);
 }
 void make_areas(int k,int current,U set){
  areas[current].push_back(set);
  for(int j=k;j<=hi;j++){int next=current+j*(j+1)/2;if(next>cutoff)break;make_areas(j+1,next,set|(one<<j));}
 }
 static int pop(U mask){return __builtin_popcountll((std::uint64_t)mask)+__builtin_popcountll((std::uint64_t)(mask>>64));}
 static bool match(const vector<U>& sets,std::size_t i=0,U occupied=0){
  if(i==sets.size())return true;
  for(U v=sets[i]&~occupied;v;v&=v-1)if(match(sets,i+1,occupied|(v&-v)))return true;
  return false;
 }
 bool visit(const vector<Segment>& ss,U used,int area){
  if(++nodes>budget){limited=true;return false;}if(area==0)return true;
  if(area<=cutoff&&std::none_of(areas[area].begin(),areas[area].end(),[&](U x){return !(x&used);}))return false;
  vector<U> horizontal,vertical;
  std::array<int,256> nextCol{},demand{};
  int best=-1,bestX=0,x=0;std::size_t least=std::numeric_limits<std::size_t>::max();
  vector<Tile> choices;
  for(std::size_t i=0;i<ss.size();x+=ss[i++].w){
   int w=ss[i].w,y=ss[i].y,h=S-y;if(h==0)continue;
   if(h<2*lo){
    int a=std::max(x,nextCol[h]);while(a<x+w){demand[h]++;a+=h+1;nextCol[h]=a;}
   }
   if((i&&ss[i-1].y<=y)||(i+1<ss.size()&&ss[i+1].y<=y))continue;
   vector<Tile> options;U mandatory=0;
   for(int k=lo;k<=std::min({hi,w,h})&&options.size()<least;k++)if(!(used&(one<<k))){
    for(int d=0;d<=1;d++){int ww=k+d,hh=k+1-d;
     if((path.empty()&&!d)||ww>w||hh>h||(ww!=w&&w-ww<lo)||(hh!=h&&h-hh<lo))continue;
     if(!path.empty()&&k<=path[0].k&&(x==0||x+ww==S)&&(y==0||y+hh==S))continue;
     options.push_back({k,x,y,ww,hh});mandatory|=one<<k;
    }
   }
   if(options.empty())return false;
   if(w<2*lo){ // Reconstruct the whole forced set even when a larger valley was truncated.
    mandatory=0;for(int k:{w-1,w})if(k>=lo&&k<=hi&&!(used&(one<<k))&&2*k+1-w<=h)mandatory|=one<<k;
    if(!mandatory)return false;horizontal.push_back(mandatory);
   }
   if(options.size()<least){least=options.size();best=static_cast<int>(i);bestX=x;choices=std::move(options);}
  }
  for(int h=1;h<2*lo;h++)if(demand[h]){U set=0;for(int k:{h-1,h})if(k>=lo&&k<=hi&&!(used&(one<<k)))set|=one<<k;if(pop(set)<demand[h])return false;for(int j=0;j<demand[h];j++)vertical.push_back(set);}
  auto assign=[](vector<U>& requests){std::sort(requests.begin(),requests.end(),[](U a,U b){return pop(a)<pop(b);});return match(requests);};
  if(best<0||!assign(horizontal)||!assign(vertical))return false;
  std::sort(choices.begin(),choices.end(),[&](const Tile&a,const Tile&b){
   auto score=[&](const Tile&z){return 1000*(z.w==ss[best].w)+500*(z.y+z.h==S)+z.k;};return score(a)>score(b);});
  for(const Tile& t:choices){
   vector<Segment> next;next.reserve(ss.size()+1);
   auto push=[&](int w,int y){if(!w)return;if(!next.empty()&&next.back().y==y)next.back().w+=w;else next.push_back({w,y});};
   for(std::size_t i=0;i<ss.size();i++){if(static_cast<int>(i)==best){push(t.w,t.y+t.h);push(ss[i].w-t.w,t.y);}else push(ss[i].w,ss[i].y);}
   path.push_back(t);
   if(visit(next,used|(one<<t.k),area-t.w*t.h/2))return true;
   path.pop_back();if(limited)return false;
  }
  return false;
 }
};
int main(int argc,char**argv){if(argc!=6)return 2;int lo=std::atoi(argv[1]),hi=std::atoi(argv[2]),start=std::atoi(argv[3]),last=std::atoi(argv[4]);auto budget=std::strtoull(argv[5],nullptr,10);
 if(lo<1||hi<lo||hi>=127||start<2||start%2||last<start||last>2048)return 2;
 for(int side=start;side<=last;side+=2){Search search(side,lo,hi,budget);bool found=search.visit({{side,0}},0,side*side/2);
 std::cout<<side<<" "<<(found?"witness":search.limited?"partial":"excluded")<<" "<<search.nodes;
 if(found)for(const auto&t:search.path)std::cout<<" "<<t.k<<","<<t.x<<","<<t.y<<","<<t.w<<","<<t.h;
 std::cout<<"\n"<<std::flush;}
}