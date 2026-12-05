// Usage: nested_windmill_pool LOCAL_MAX_SIDE TARGET_SIDE STATE_LIMIT SOLUTION_LIMIT
// First enumerate every recursively guillotine/windmill rectangle whose
// dimensions are bounded by LOCAL_MAX_SIDE. Add these verified local trees
// to the individual oblongs 1..51, and close the entire inventory under
// guillotine joins up to TARGET_SIDE. Search both square guillotine roots
// and a square windmill containing five enriched rectangles. Each positive
// output row includes its label mask and its complete integer coordinates.
// Independent dimension and disjoint-label checks precede each combination.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <unordered_map>
#include <unordered_set>
#include <vector>
using Mask=std::uint64_t;
struct Child{int id,x,y,w,h;};
struct Node{Mask mask;int w,h;std::vector<Child> children;};
struct Ori{int id,w,h;Mask m;};
struct Piece{int k,x,y,w,h;};
struct Closure{
  int side,limit,want;std::vector<int> targets;std::vector<int> labels;std::vector<Node> nodes;
  std::unordered_set<Mask> known;std::array<std::vector<std::array<int,2>>,177> edges;
  std::size_t done=0;int rounds=0;unsigned long long triples=0;
  Closure(const std::vector<int>& ks,int s,int sm,int l):side(s),limit(l),want(sm),labels(ks){
    for(int i=0;i<(int)ks.size();i++)add(Mask(1)<<i,ks[i],ks[i]+1,{});
  }
  bool add(Mask m,int w,int h,std::vector<Child> ch){
    if(w>side||h>side||w<1||h<1)return false;
    if(w>h){std::swap(w,h);for(auto &c:ch){std::swap(c.x,c.y);std::swap(c.w,c.h);}}
    if(w>want||!known.insert((m<<8)|w).second)return false;
    nodes.push_back({m,w,h,std::move(ch)});
    if(w==want&&h==side)targets.push_back(nodes.size()-1);
    return true;
  }
  void place(int id,int x,int y,int w,int h,std::vector<Piece>& p)const{
    const Node&a=nodes[id];if(a.children.empty()){p.push_back({labels[id],x,y,w,h});return;}
    bool flip=w!=a.w;for(auto c:a.children){if(flip)place(c.id,x+c.y,y+c.x,c.h,c.w,p);else place(c.id,x+c.x,y+c.y,c.w,c.h,p);}
  }
  bool run(){
    std::size_t old=0;
    while(nodes.size()<(std::size_t)limit){rounds++;
      for(;done<nodes.size()&&nodes.size()<(std::size_t)limit;done++){
        auto w=nodes[done].w,h=nodes[done].h;const Mask m=nodes[done].mask;
        for(int o=0;o<(w==h?1:2);o++){int s=o?h:w,a=o?w:h;
          for(auto edge:edges[s]){int j=edge[0],b=edge[1];if(a+b>side||(m&nodes[j].mask))continue;add(m|nodes[j].mask,s,a+b,{{int(done),0,0,s,a},{j,0,a,s,b}});}
        }
        edges[w].push_back({int(done),h});if(w!=h)edges[h].push_back({int(done),w});
      }
      if(nodes.size()>=(std::size_t)limit)break;
      std::size_t before=nodes.size();std::vector<Ori> all;
      std::vector<std::vector<Ori>> byH(side+1),byW(side+1);std::unordered_map<int,std::vector<Ori>> dims;
      for(int i=0;i<(int)before;i++){const auto &n=nodes[i];for(int o=0;o<(n.w==n.h?1:2);o++){Ori v={i,o?n.h:n.w,o?n.w:n.h,n.mask};all.push_back(v);byH[v.h].push_back(v);byW[v.w].push_back(v);dims[v.w*(side+1)+v.h].push_back(v);}}
      for(auto lo:all){if(nodes.size()>=(std::size_t)limit)break;
        for(auto ri:all){const int W=lo.w+ri.w,c=lo.h,d=ri.h;if(W>side||d<=c||lo.m&ri.m)continue;
          const Mask pair=lo.m|ri.m;
          for(auto ce:byH[d-c]){const int a=lo.w-ce.w;if(a<=0||ce.m&pair)continue;const Mask three=ce.m|pair;
            for(auto le:byW[a]){const int H=c+le.h;if(H<=d||H>side||le.m&three)continue;
              auto it=dims.find((W-a)*(side+1)+H-d);if(it==dims.end())continue;const Mask four=three|le.m;triples++;
              for(auto to:it->second){if(to.m&four)continue;if(std::size_t(std::max({lo.id,ri.id,ce.id,le.id,to.id}))<old)continue;
                add(four|to.m,W,H,{{lo.id,0,0,lo.w,c},{ri.id,lo.w,0,ri.w,d},{le.id,0,c,a,le.h},{to.id,a,d,to.w,to.h},{ce.id,a,c,ce.w,ce.h}});
              }
            }
          }
        }
      }
      old=before;if(nodes.size()==before)break;
    }return nodes.size()<(std::size_t)limit;
  }
};
struct Global {
 int side=176,limit,smallLimit;std::vector<Node> n;std::unordered_map<Mask,int> ids;
 std::array<std::vector<std::array<int,2>>,177> edges;std::vector<int> square;
 struct Group{int w,h;Mask must;std::vector<int> ids;};
 std::vector<Group> group;std::array<std::vector<int>,177> byW,byH;std::array<int,177*177> lookup{};
 std::unordered_set<Mask> added;int countAnswers=0;unsigned long long examined=0,geometries=0,tries=0;
 Global(int lim,int L):limit(lim),smallLimit(L){
  for(int k=1;k<=51;k++)add(Mask(1)<<(k-1),k,k+1,{});
 }
 int add(Mask m,int w,int h,std::vector<Child> cs){
  if(w>h){std::swap(w,h);for(auto &c:cs){std::swap(c.x,c.y);std::swap(c.w,c.h);}}
  if(h>side)return -1;Mask key=(m<<8)|w;auto [it,newborn]=ids.emplace(key,int(n.size()));if(!newborn)return it->second;
  int i=n.size();n.push_back({m,w,h,std::move(cs)});if(w==side&&h==side)square.push_back(i);return i;
 }
 void graft(const Closure& small){
  std::vector<int> mapping(small.nodes.size());
  for(int i=0;i<(int)small.nodes.size();i++){const auto&t=small.nodes[i];std::vector<Child> cs=t.children;for(auto& c:cs)c.id=mapping[c.id];mapping[i]=add(t.mask,t.w,t.h,std::move(cs));}
 }
 bool slices(){
  for(int i=0;i<(int)n.size()&&(int)n.size()<limit;i++){const int w=n[i].w,h=n[i].h;const Mask m=n[i].mask;
    for(int o=0;o<(w==h?1:2);o++){const int s=o?h:w,a=o?w:h;
      for(auto [j,b]:edges[s]){if(a+b>side||(m&n[j].mask))continue;
        add(m|n[j].mask,s,a+b,{{i,0,0,s,a},{j,0,a,s,b}});}
    }
    edges[w].push_back({i,h});if(w!=h)edges[h].push_back({i,w});
  }
  return int(n.size())<limit;
 }
 void place(int id,int x,int y,int w,int h,std::vector<Piece>&p)const{
  if(n[id].children.empty()){p.push_back({id+1,x,y,w,h});return;}bool flip=w!=n[id].w;
  for(auto c:n[id].children){if(flip)place(c.id,x+c.y,y+c.x,c.h,c.w,p);else place(c.id,x+c.x,y+c.y,c.w,c.h,p);}
 }
 void emit(Mask m,const std::vector<Child>& blocks){
  if(!added.insert(m).second)return;std::vector<Piece>p;for(auto c:blocks)place(c.id,c.x,c.y,c.w,c.h,p);countAnswers++;
  std::cout<<"found "<<std::hex<<m<<std::dec;for(auto b:p)std::cout<<" "<<b.k<<","<<b.x<<","<<b.y<<","<<b.w<<","<<b.h;std::cout<<std::endl;
 }
 int g(int w,int h)const{return lookup[w*177+h];}
 void root(int maxAns){
  for(int id:square)emit(n[id].mask,{{id,0,0,side,side}});
  lookup.fill(-1);for(int i=0;i<(int)n.size();i++){const auto a=n[i];for(int o=0;o<(a.w==a.h?1:2);o++){
   int w=o?a.h:a.w,h=o?a.w:a.h;if(w>=side||h>=side)continue;int &bucket=lookup[w*177+h];
   if(bucket<0){bucket=group.size();group.push_back({w,h,a.mask,{}});byW[w].push_back(bucket);byH[h].push_back(bucket);}
   group[bucket].ids.push_back(i);group[bucket].must&=a.mask;}}
  struct Loc{int g,x,y;};std::array<Loc,5> cells;std::array<int,5> selected;
  auto assign=[&](auto&&self,int k,Mask m)->void{if(countAnswers>=maxAns)return;if(k==5){
   std::vector<Child> cs;for(int i=0;i<5;i++){const auto &b=cells[i];const auto &q=group[b.g];cs.push_back({selected[i],b.x,b.y,q.w,q.h});}emit(m,cs);return;}
   tries++;for(int id:group[cells[k].g].ids){const Mask p=n[id].mask;if(p&m)continue;selected[k]=id;self(self,k+1,m|p);}
  };
  for(int b=1;b<side&&countAnswers<maxAns;b++)for(int il:byW[b]){const auto&lo=group[il];const int c=lo.h;
    for(int ir:byW[side-b]){const auto&ri=group[ir];const int d=ri.h;if(d<=c||(lo.must&ri.must))continue;const Mask two=lo.must|ri.must;
      for(int ie:byH[side-c]){const auto&le=group[ie];const int a=le.w;if(a>=b||(two&le.must))continue;
       int it=g(side-a,side-d),ic=g(b-a,d-c);if(it<0||ic<0)continue;examined++;const Mask three=two|le.must;
       if((three&group[it].must)||((three|group[it].must)&group[ic].must))continue;geometries++;
       cells={{{il,0,0},{ir,b,0},{ie,0,c},{it,a,d},{ic,a,c}}};std::sort(cells.begin(),cells.end(),[&](auto x,auto y){return group[x.g].ids.size()<group[y.g].ids.size();});
       assign(assign,0,0);
      }
    }
  }
 }
};
int main(int argc,char**argv){
 if(argc!=5)return 2;int L=std::stoi(argv[1]),side=std::stoi(argv[2]),limit=std::stoi(argv[3]),maxAns=std::stoi(argv[4]);
 if((side!=126&&side!=176)||L>side||L<2||limit<52||maxAns<1)return 2;
 std::vector<int> ks;for(int k=1;k<=51&&k+1<=L;k++)ks.push_back(k);
 Closure small(ks,L,L,300000);bool localOK=small.run();std::cout<<"local "<<L<<" "<<small.nodes.size()<<" "<<localOK<<std::endl;
 Global all(limit,L);all.side=side;all.graft(small);bool full=all.slices();std::cout<<"global "<<all.n.size()<<" "<<full<<" pure "<<all.square.size()<<std::endl;
 all.root(maxAns);std::cout<<"end "<<all.countAnswers<<" "<<all.examined<<" "<<all.geometries<<" "<<all.tries<<std::endl;
}
