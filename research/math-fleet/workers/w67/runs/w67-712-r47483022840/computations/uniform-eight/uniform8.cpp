// Exact maximum for uniform tetrahedron-free templates on eight colours.
// Input is the independently certified list of dense seven-colour ordinary parents.
// Ordinary triples form a tetrahedron-free 3-graph. An arc i -> j denotes iij.
// Each outgoing neighbourhood is independent in the link of its tail, and
// two opposite arcs cannot coexist. We maximize arcs + 2 ordinary triples.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <stdexcept>
#include <unordered_set>
#include <vector>
using Mask = std::uint64_t;
using namespace std;
struct Universe {
  int n, index[8][8][8]{};
  vector<array<int,3>> triple;
  vector<Mask> tetra;
  explicit Universe(int n): n(n) {
    // New vertices occur last, so deleting the final vertex takes a prefix mask.
    for (int k=2;k<n;k++) for(int j=1;j<k;j++) for(int i=0;i<j;i++){
      int t=triple.size(); triple.push_back({i,j,k});
      array<int,3> a={i,j,k}; do {index[a[0]][a[1]][a[2]]=t;} while(next_permutation(a.begin(),a.end()));
    }
    for(int l=3;l<n;l++) for(int k=2;k<l;k++) for(int j=1;j<k;j++) for(int i=0;i<j;i++)
      tetra.push_back(bit(i,j,k)|bit(i,j,l)|bit(i,k,l)|bit(j,k,l));
  }
  Mask bit(int a,int b,int c)const{return Mask(1)<<index[a][b][c];}
  bool legal(Mask x)const{for(auto t:tetra)if((x&t)==t)return false;return true;}
  pair<Mask,int> canonical(Mask g) const {
    vector<pair<int,int>> order(n);for(int k=0;k<n;k++)order[k]={0,k};
    for(Mask t=g;t;t&=t-1){auto [a,b,c]=triple[countr_zero(t)];order[a].first++;order[b].first++;order[c].first++;}
    sort(order.begin(),order.end());array<int,8> names{};Mask key=~Mask(0);int aut=0;
    auto visit=[&](auto&& rec,int first)->void{
      if(first==n){
        Mask out=0;for(Mask t=g;t;t&=t-1){auto[a,b,c]=triple[countr_zero(t)];out|=bit(names[a],names[b],names[c]);}
        if(out<key){key=out;aut=1;}else if(out==key)aut++;
        return;
      }
      int end=first+1;while(end<n && order[end].first==order[first].first)end++;
      do {for(int i=first;i<end;i++)names[order[i].second]=i;rec(rec,end);}
      while(next_permutation(order.begin()+first,order.begin()+end));
    };
    visit(visit,0);return {key,aut};
  }
};
struct Orient {
  const Universe& u;Mask f;int upper[8][256]{},best=-1; long long visits=0;
  vector<int> options[8];array<int,8> chosen{},win{};
  Orient(const Universe& u,Mask f):u(u),f(f){
    for(int i=0;i<8;i++)for(int set=0;set<256;set++){
      if(set&(1<<i))continue;
      bool ok=true;
      for(int j=0;j<8;j++)if(set&(1<<j))for(int k=j+1;k<8;k++)
        if((set&(1<<k))&&(f&u.bit(i,j,k)))ok=false;
      if(ok)options[i].push_back(set);
    }
    for(int i=0;i<8;i++){
      sort(options[i].begin(),options[i].end(),[](int a,int b){return popcount(unsigned(a))>popcount(unsigned(b));});
      for(int ban=0;ban<256;ban++)for(int set:options[i])if(!(set&ban)){
        upper[i][ban]=popcount(unsigned(set));break;}
    }
  }
  void visit(int i,int count,array<int,8> ban){
    visits++;int bound=count;
    for(int j=i;j<8;j++)bound+=upper[j][ban[j]];
    if(bound<=best)return;
    if(i==8){best=count;win=chosen;return;}
    for(int set:options[i])if(!(ban[i]&set)){
      auto next=ban;for(int j=i+1;j<8;j++)if(set&(1<<j))next[j]|=1<<i;
      chosen[i]=set;visit(i+1,count+popcount(unsigned(set)),next);
    }
  }
};
int main(){
  Universe eight(8);set<Mask> seen;long long labelled=0,arcNodes=0,totalParents=0,validExtensions=0;
  map<pair<int,int>,int> hist;vector<array<long long,4>> rows;int best=-1;Mask winMask=0;array<int,8> winOutgoing{};
  // The (3,3,2) cyclic partition gives score 93. A template with score >=93
  // has E>=33 since A<=28. A densest seven-deletion has >=ceil(5*33/8)=21
  // ordinary triples. Every dense seven-parent has <=17 arcs, so A<=24 and
  // E>=35. A densest seven-deletion now has >=ceil(5*35/8)=22 triples.
  Mask parent;int edges,arcs;
  while(cin>>parent>>edges>>arcs){
    if(edges<22)continue;totalParents++;
    int minimum=35-edges;
    for(Mask link=0;link<(Mask(1)<<21);link++){if(popcount(link)<minimum)continue;
      Mask g=parent|(link<<35);if(!eight.legal(g))continue;validExtensions++;
      auto [key,aut]=eight.canonical(g);if(!seen.insert(key).second)continue;
      if(!aut || 40320%aut)throw runtime_error("invalid stabilizer");labelled+=40320/aut;
      Orient solver(eight,key);solver.visit(0,0,{});arcNodes+=solver.visits;
      int e=popcount(key),a=solver.best;hist[{e,a}]++;rows.push_back({(long long)key,e,a,40320/aut});
      if(2*e+a>best){best=2*e+a;winMask=key;winOutgoing=solver.win;}
    }
  }
  if(totalParents!=90||best<93)throw runtime_error("parent roster or cyclic witness missing");
  cout<<"{\"parents\":"<<totalParents<<",\"ordinary_labelled\":"<<labelled<<",\"ordinary_orbits\":"<<seen.size()<<",\"valid_extensions\":"<<validExtensions<<",\"arc_nodes\":"<<arcNodes<<",\"best\":"<<best
    <<",\"ordered_accepted\":"<<3*best<<",\"ordered_total\":512,\"witness\":{\"ordinary\":"<<"\""<<winMask<<"\""<<",\"outgoing\":[";
  for(int i=0;i<8;i++){if(i)cout<<",";cout<<winOutgoing[i];}cout<<"]},\"histogram\":[";
  bool comma=false;for(auto [key,count]:hist){if(comma)cout<<",";comma=true;cout<<"["<<key.first<<","<<key.second<<","<<count<<"]";}
  cout<<"],\"rows\":[";comma=false;for(auto row:rows){if(comma)cout<<",";comma=true;cout<<"[\""<<row[0]<<"\","<<row[1]<<","<<row[2]<<","<<row[3]<<"]";}
  cout<<"]}\n";
}
