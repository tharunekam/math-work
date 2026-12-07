// Generate all rectangles on the given labels that are recursively built from
// one oblong, a full-edge guillotine cut or a five-rectangle windmill.
// Stream format: ID targetWidth targetHeight n stateLimit labels...
// Input dimensions are at most 176 and labels lie in 1..51. Each distinct state
// is determined by a piece mask and one sorted dimension (area fixes the other).
// The output completeness flag records both the state and 100-solution caps.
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
    while(nodes.size()<(std::size_t)limit&&targets.size()<100){rounds++;
      for(;done<nodes.size()&&nodes.size()<(std::size_t)limit&&targets.size()<100;done++){
        auto w=nodes[done].w,h=nodes[done].h;const Mask m=nodes[done].mask;
        for(int o=0;o<(w==h?1:2);o++){int s=o?h:w,a=o?w:h;
          for(auto edge:edges[s]){int j=edge[0],b=edge[1];if(a+b>side||(m&nodes[j].mask))continue;add(m|nodes[j].mask,s,a+b,{{int(done),0,0,s,a},{j,0,a,s,b}});}
        }
        edges[w].push_back({int(done),h});if(w!=h)edges[h].push_back({int(done),w});
      }
      if(nodes.size()>=(std::size_t)limit||targets.size()>=100)break;
      std::size_t before=nodes.size();std::vector<Ori> all;
      std::vector<std::vector<Ori>> byH(side+1),byW(side+1);std::unordered_map<int,std::vector<Ori>> dims;
      for(int i=0;i<(int)before;i++){const auto &n=nodes[i];for(int o=0;o<(n.w==n.h?1:2);o++){Ori v={i,o?n.h:n.w,o?n.w:n.h,n.mask};all.push_back(v);byH[v.h].push_back(v);byW[v.w].push_back(v);dims[v.w*(side+1)+v.h].push_back(v);}}
      for(auto lo:all){if(nodes.size()>=(std::size_t)limit||targets.size()>=100)break;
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
int main(){int id,w,h,n,limit;while(std::cin>>id>>w>>h>>n>>limit){
 std::vector<int>ks;for(int i=0,k;i<n;i++){std::cin>>k;if(k<=std::min(w,h)&&k+1<=std::max(w,h))ks.push_back(k);}
 Closure f(ks,std::max(w,h),std::min(w,h),limit);bool full=f.run();
 std::cout<<id<<" "<<f.nodes.size()<<" "<<f.rounds<<" "<<f.triples<<" "<<(full&&f.targets.size()<100)<<" "<<f.targets.size()<<std::endl;
 for(int target:f.targets){std::vector<Piece> p;f.place(target,0,0,w,h,p);std::cout<<"found";for(auto b:p)std::cout<<" "<<b.k<<","<<b.x<<","<<b.y<<","<<b.w<<","<<b.h;std::cout<<std::endl;}
}}
