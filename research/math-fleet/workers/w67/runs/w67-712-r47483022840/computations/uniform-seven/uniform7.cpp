// Exact maximum for uniform-weight tetrahedron-free templates on seven colours.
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
  int n, index[7][7][7]{};
  vector<array<int,3>> triple;
  vector<Mask> tetra;
  vector<vector<int>> perm;
  explicit Universe(int n): n(n) {
    // New vertices occur last, so deleting the final vertex takes a prefix mask.
    for (int k=2;k<n;k++) for(int j=1;j<k;j++) for(int i=0;i<j;i++){
      int t=triple.size(); triple.push_back({i,j,k});
      array<int,3> a={i,j,k}; do {index[a[0]][a[1]][a[2]]=t;} while(next_permutation(a.begin(),a.end()));
    }
    for(int l=3;l<n;l++) for(int k=2;k<l;k++) for(int j=1;j<k;j++) for(int i=0;i<j;i++)
      tetra.push_back(bit(i,j,k)|bit(i,j,l)|bit(i,k,l)|bit(j,k,l));
    vector<int> p(n); iota(p.begin(),p.end(),0); do{
      vector<int> pi; for(auto [a,b,c]:triple)pi.push_back(index[p[a]][p[b]][p[c]]);
      perm.push_back(move(pi));
    }while(next_permutation(p.begin(),p.end()));
  }
  Mask bit(int a,int b,int c)const{return Mask(1)<<index[a][b][c];}
  bool legal(Mask x)const{for(auto t:tetra)if((x&t)==t)return false;return true;}
  void markOrbit(Mask mask,unordered_set<Mask>& all)const{
    for(const auto& p:perm){
      Mask out=0;for(Mask m=mask;m;m&=m-1)out|=Mask(1)<<p[countr_zero(m)];
      all.insert(out);
    }
  }
};
struct Orient {
  const Universe& u;Mask f;int upper[7][128]{},best=-1; long long visits=0;
  vector<int> options[7];array<int,7> chosen{},win{};
  Orient(const Universe& u,Mask f):u(u),f(f){
    for(int i=0;i<7;i++)for(int set=0;set<128;set++){
      if(set&(1<<i))continue;
      bool ok=true;
      for(int j=0;j<7;j++)if(set&(1<<j))for(int k=j+1;k<7;k++)
        if((set&(1<<k))&&(f&u.bit(i,j,k)))ok=false;
      if(ok)options[i].push_back(set);
    }
    for(int i=0;i<7;i++){
      sort(options[i].begin(),options[i].end(),[](int a,int b){return popcount(unsigned(a))>popcount(unsigned(b));});
      for(int ban=0;ban<128;ban++)for(int set:options[i])if(!(set&ban)){
        upper[i][ban]=popcount(unsigned(set));break;}
    }
  }
  void visit(int i,int count,array<int,7> ban){
    visits++;int bound=count;
    for(int j=i;j<7;j++)bound+=upper[j][ban[j]];
    if(bound<=best)return;
    if(i==7){best=count;win=chosen;return;}
    for(int set:options[i])if(!(ban[i]&set)){
      auto next=ban;for(int j=i+1;j<7;j++)if(set&(1<<j))next[j]|=1<<i;
      chosen[i]=set;visit(i+1,count+popcount(unsigned(set)),next);
    }
  }
};
int main(){
  Universe six(6),seven(7);unordered_set<Mask> seen6,seen7;
  vector<Mask> parents;
  // Any putative score >= 62 has E >= 21 because at most C(7,2) = 21 arcs.
  // Some six-vertex deletion has >= ceil(4 E / 7) >= 12 edges.
  for(Mask f=0;f<(Mask(1)<<20);f++)if(popcount(f)>=12 && !seen6.contains(f) && six.legal(f)){
    parents.push_back(f);six.markOrbit(f,seen6);
  }
  int best=-1;Mask bestOrd=0;array<int,7> bestArcs{};long long visits=0;
  map<pair<int,int>,int> hist; vector<array<long long,4>> records;
  for(auto f:parents)for(Mask link=0;link<(Mask(1)<<15);link++){
    int e=popcount(f)+popcount(link);if(e<21)continue;
    Mask g=f|(link<<20);if(seen7.contains(g)||!seven.legal(g))continue;
    seven.markOrbit(g,seen7);
    Orient solver(seven,g);solver.visit(0,0,{});
    int a=solver.best;visits+=solver.visits;hist[{e,a}]++;
    records.push_back({(long long)g,e,a,solver.visits});
    if(a+2*e>best){best=a+2*e;bestOrd=g;bestArcs=solver.win;}
  }
  if(best<62)throw runtime_error("cyclic benchmark missing");
  cout<<"{\n\"ordinary6_dense_orbits\":"<<parents.size()<<",\"ordinary7_dense_labelled\":"<<seen7.size()
      <<",\"ordinary7_dense_orbits\":"<<records.size()<<",\"nodes\":"<<visits
      <<",\"best\":"<<best<<",\"ordered_accepted\":"<<3*best<<",\"ordered_total\":343"
      <<",\"witness\":{\"ordinary\":"<<bestOrd<<",\"outgoing\":[";
  for(int i=0;i<7;i++){if(i)cout<<",";cout<<bestArcs[i];}
  cout<<"]},\"histogram\":[";
  bool comma=false;for(auto [key,count]:hist){if(comma)cout<<",";comma=true;cout<<"["<<key.first<<","<<key.second<<","<<count<<"]";}
  cout<<"],\"rows\":[";comma=false;for(auto row:records){if(comma)cout<<",";comma=true;cout<<"["<<row[0]<<","<<row[1]<<","<<row[2]<<","<<row[3]<<"]";}
  cout<<"]}\n";
}
