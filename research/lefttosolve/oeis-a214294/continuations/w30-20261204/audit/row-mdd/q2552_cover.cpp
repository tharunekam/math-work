// Direct physical exact-cover catalogue. All live tiles must touch a core cell.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <set>
#include <vector>
using namespace std;
using Id=uint64_t;constexpr int n=17,w=19;
struct Tile {array<int,5> cells;uint64_t shared=0;};
struct Search {
 vector<Tile> shapes;array<vector<int>,w*w> near;
 array<int,w*w> occ{},available{};vector<int> ban,core,placed;
 uint64_t nodes=0,complete=0;set<array<Id,3>> rows;
 Search(){
  for(int r=0;r<n;++r)for(int c=0;c<n;++c)core.push_back(r*w+c);
  for(int r=0;r<n;++r)for(int c=0;c<n;++c)for(int a:{0,2})for(int b:{0,2}){
   Tile t;unsigned k=0;bool touch=false;
   for(int x=0;x<3;++x)for(int y=0;y<3;++y)if(x==a||y==b){
    int p=(r+x)*w+c+y;t.cells[k++]=p;touch|=(r+x<n&&c+y<n);
   }
   if(!touch)continue;
   if(r+2>=16&&c+2>=16&&(r+a>=16||c+b>=16))
     t.shared=Id(1)<<(4*(3*(r-14)+c-14)+a+b/2);
   int id=shapes.size();shapes.push_back(t);for(int p:t.cells)near[p].push_back(id);
  }
  ban.resize(shapes.size());for(int p=0;p<w*w;++p)available[p]=near[p].size();
 }
 void cell(int p,int delta){
  occ[p]+=delta;for(int t:near[p]){int old=ban[t];ban[t]+=delta;
   if(!old||!ban[t])for(int v:shapes[t].cells)available[v]-=delta;}
 }
 void visit(Id shared){
  ++nodes;int pivot=-1,best=999;
  for(int p:core)if(!occ[p]&&available[p]<best){pivot=p;best=available[p];if(!best)return;}
  if(pivot<0){
    ++complete;Id east=0,south=0;
    for(int i=0;i<16;++i)for(int j=0;j<2;++j){
      if(occ[i*w+17+j])east|=Id(1)<<(2*i+j);
      if(occ[(17+j)*w+i])south|=Id(1)<<(2*i+j);
    }
    rows.insert({east,south,shared});return;
  }
  for(int t:near[pivot])if(!ban[t]){
    for(int p:shapes[t].cells)cell(p,1);
    visit(shared|shapes[t].shared);
    for(int p:shapes[t].cells)cell(p,-1);
  }
 }
};
int main(int argc, char**argv){
 if(argc!=2)return 2;
 set<array<Id,3>> result;
 for(auto pair:array<array<int,2>,4>{{{0,2},{0,32},{3,50},{35,48}}}){
   Search s;for(int v:pair)s.cell((v/16)*w+v%16,1);
   s.visit(0);cerr<<pair[0]<<' '<<pair[1]<<' '<<s.nodes<<' '<<s.complete<<' '<<s.rows.size()<<endl;
   result.insert(s.rows.begin(),s.rows.end());
 }
 ofstream out(argv[1]);for(auto r:result)out<<r[0]<<" "<<r[1]<<" "<<r[2]<<"\n";
}
