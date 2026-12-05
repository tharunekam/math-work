#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <unordered_set>
#include <vector>
#include <tuple>
using M=std::uint64_t;
constexpr int side=176;
struct Item {M mask; int w,h;};
struct O {int index,w,h;};
struct Library {
 M target;int limit;bool changed=false;
 std::vector<Item> items;std::vector<O> orientations;
 std::array<std::vector<O>,side+1> byW{},byH{};
 std::vector<std::vector<O>> bySize;
 std::array<std::unordered_set<M>,side+1> seen;
 std::uint64_t joins=0,wind=0,peakWind=0;
 explicit Library(M m,int n):target(m),limit(n),bySize((side+1)*(side+1)){
   for(M v=m;v;v&=v-1){int k=std::countr_zero(v)+1;add(v&-v,k,k+1);}
 }
 void add(M m,int w,int h){
   if(w>h)std::swap(w,h);
   if(h>side||!seen[w].insert(m).second)return;
   items.push_back({m,w,h});changed=true;
 }
 void orient(O o){
   orientations.push_back(o);byW[o.w].push_back(o);byH[o.h].push_back(o);
   bySize[o.w*(side+1)+o.h].push_back(o);
 }
 void combine(std::size_t i){
   auto p=items[i];
   for(int d=0;d<(p.w==p.h?1:2);++d){
     int w=d?p.h:p.w,h=d?p.w:p.h;
     for(const auto& q:byH[h]){
       if(w+q.w>side || (items[q.index].mask&p.mask))continue;
       ++joins;add(items[q.index].mask|p.mask,w+q.w,h);
     }
   }
   orient({static_cast<int>(i),p.w,p.h});
   if(p.w!=p.h)orient({static_cast<int>(i),p.h,p.w});
 }
 void mills(){
   auto mask=[&](O o){return items[o.index].mask;};
   for(const O e:orientations){
     for(const O a:orientations){
       if(a.w<=e.w || a.h+e.h>=side || (mask(a)&mask(e)))continue;
       int l=a.w-e.w,b=a.h;const M ea=mask(e)|mask(a);
       for(const O d:byW[l]){
         if(d.h<=e.h || b+d.h>side || (ea&mask(d)))continue;
         int t=d.h-e.h;const M ead=ea|mask(d);
         for(const O u:byH[b+e.h]){
           if(a.w+u.w>side || (ead&mask(u)))continue;
           const M eadu=ead|mask(u);
           for(const O c:bySize[(u.w+e.w)*(side+1)+t]){
             if(eadu&mask(c))continue;
             ++wind;add(eadu|mask(c),a.w+u.w,b+d.h);
           }
         }
       }
     }
   }
 }
 void run(){
   std::size_t indexed=0;
   unsigned rounds=0;
   for(;;){
     for(;indexed<items.size();++indexed)combine(indexed);
     if(static_cast<int>(items.size())>limit){std::cout<<"capped\n";break;}
     changed=false;mills();++rounds;
     if(!changed)break;
   }
   bool solved=seen[side].contains(target);
   std::cout<<"items "<<items.size()<<" rounds "<<rounds<<" binary "<<joins<<" mills "<<wind<<" full "<<solved<<"\n";
   for(auto t:items)std::cout<<"rect "<<t.w<<" "<<t.h<<" "<<std::hex<<t.mask<<std::dec<<"\n";
 }
};
int main(int argc,char** argv){ if(argc!=3)return 2;Library x(std::stoull(argv[1],nullptr,16),std::stoi(argv[2]));x.run(); }

