// An exact dense ordinary census and arc optimization for ten uniform colours.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;
using Mask=__uint128_t;
int low(Mask s){auto lo=uint64_t(s);return lo?countr_zero(lo):64+countr_zero(uint64_t(s>>64));}
int weight(Mask s){return popcount(uint64_t(s))+popcount(uint64_t(s>>64));}
string show(Mask m){if(!m)return "0";string s;while(m){s+=char('0'+m%10);m/=10;}reverse(s.begin(),s.end());return s;}
struct Universe{
  int index[10][10][10]{};vector<array<int,3>> triple;
  Universe(){for(int k=2;k<10;k++)for(int j=1;j<k;j++)for(int i=0;i<j;i++){
    int off=triple.size();array<int,3> a={i,j,k};triple.push_back(a);
    do{index[a[0]][a[1]][a[2]]=off;}while(next_permutation(a.begin(),a.end()));
  }}
  Mask bit(int i,int j,int k)const{return Mask(1)<<index[i][j][k];}
  pair<Mask,int> canonical(Mask g) const {
    array<array<int,10 >,10> joint{};array<pair<array<int,10>,int >,10> order;
    for(Mask t=g;t;t&=t-1){auto[i,j,k]=triple[low(t)];
      for(auto [a,b]:{pair{i,j},pair{i,k},pair{j,k}}){joint[a][b]++;joint[b][a]++;}}
    for(int i=0;i<10;i++){auto sig=joint[i];sort(sig.begin(),sig.end());order[i]={sig,i};}
    sort(order.begin(),order.end());array<int,10> names{};Mask key=~Mask(0);int aut=0;
    auto visit=[&](auto&& rec,int first)->void{
      if(first==10){Mask m=0;for(Mask t=g;t;t&=t-1){auto[a,b,c]=triple[low(t)];m|=bit(names[a],names[b],names[c]);}
        if(m<key){key=m;aut=1;}else if(m==key)aut++;return;}
      int end=first+1;while(end<10&&order[end].first==order[first].first)end++;
      do{for(int i=first;i<end;i++)names[order[i].second]=i;rec(rec,end);}
      while(next_permutation(order.begin()+first,order.begin()+end));
    };
    visit(visit,0);return {key,aut};
  }
};
struct Orient {
  const Universe& u;Mask f;int upper[10][1024]{},best=-1; long long visits=0;
  vector<int> options[10];array<int,10> chosen{},win{};
  Orient(const Universe& u,Mask f):u(u),f(f){
    for(int i=0;i<10;i++)for(int set=0;set<1024;set++){
      if(set&(1<<i))continue;
      bool ok=true;
      for(int j=0;j<10;j++)if(set&(1<<j))for(int k=j+1;k<10;k++)
        if((set&(1<<k))&&(f&u.bit(i,j,k)))ok=false;
      if(ok)options[i].push_back(set);
    }
    for(int i=0;i<10;i++){
      sort(options[i].begin(),options[i].end(),[](int a,int b){return popcount(unsigned(a))>popcount(unsigned(b));});
      for(int ban=0;ban<1024;ban++)for(int set:options[i])if(!(set&ban)){
        upper[i][ban]=popcount(unsigned(set));break;}
    }
  }
  void visit(int i,int count,array<int,10> ban){
    visits++;int bound=count;
    for(int j=i;j<10;j++)bound+=upper[j][ban[j]];
    if(bound<=best)return;
    if(i==10){best=count;win=chosen;return;}
    for(int set:options[i])if(!(ban[i]&set)){
      auto next=ban;for(int j=i+1;j<10;j++)if(set&(1<<j))next[j]|=1<<i;
      chosen[i]=set;visit(i+1,count+popcount(unsigned(set)),next);
    }
  }
};

// Enumerate graph links by their missing pairs. A missing pair must hit the
// triangle induced by each ordinary parent triple. Branch on its first chosen
// missing edge and force its earlier alternatives present to prevent duplicates.
constexpr uint64_t allPairs=(uint64_t(1)<<36)-1;
struct Links{
  vector<uint64_t> obstructions;int cap;vector<uint64_t> links;
  Links(const Universe& u,Mask g,int oldEdges):cap(oldEdges+36-74){
    int p[9][9]{},id=0;for(int j=1;j<9;j++)for(int i=0;i<j;i++)p[i][j]=p[j][i]=id++;
    for(Mask t=g;t;t&=t-1){auto[i,j,k]=u.triple[low(t)];obstructions.push_back((uint64_t(1)<<p[i][j])|(uint64_t(1)<<p[i][k])|(uint64_t(1)<<p[j][k]));}
  }
  void complete(uint64_t absent,uint64_t free,int left){
    links.push_back(allPairs^absent);if(!left)return;
    while(free){uint64_t b=free&-free;free^=b;complete(absent|b,free,left-1);}
  }
  void enumerate(uint64_t absent,uint64_t present){
    int size=popcount(absent);if(size>cap)return;
    uint64_t branch=0;int least=4;
    for(uint64_t q:obstructions)if(!(q&absent)){
      uint64_t choices=q&~present;int n=popcount(choices);if(!n)return;
      if(n<least){least=n;branch=choices;}
    }
    if(!branch){complete(absent,allPairs&~(absent|present),cap-size);return;}
    while(branch){uint64_t b=branch&-branch;branch^=b;enumerate(absent|b,present);present|=b;}
  }
};
int main(){
  Universe u;set<Mask> seen;map<pair<int,int>,int> hist;vector<array<string,4>> rows;
  int best=-1,parents=0;long long labelled=0,valid=0,nodes=0;Mask win=0;array<int,10> arcs{};
  string token;int e,a;
  // If the score A+2E is at least 183, the disjoint forbidden outgoing forks give E>=74.
  // Indeed E + sum_i choose(d_i,2) <= 120, and for fixed A this convex sum is
  // minimized by degrees floor(A/10) and ceil(A/10). Check the finite arithmetic below.
  for(int E=0;E<74;E++)for(int A=0;A<=45;A++)if(A+2*E>=183){
    int q=A/10,r=A%10;if(E+10*q*(q-1)/2+r*q<=120)throw runtime_error("bad degree reduction");}
  // A densest nine-deletion has >= ceil(7*74/10)=52 distinct triples.
  while(cin>>token>>e>>a){if(e<52)continue;parents++;Mask parent=0;
    for(char c:token){if(c<'0'||c>'9')throw runtime_error("bad parent");parent=10*parent+c-'0';}
    Links search(u,parent,e);search.enumerate(0,0);
    for(uint64_t link:search.links){valid++;Mask g=Mask(parent)|(Mask(link)<<84);
      auto [key,aut]=u.canonical(g);if(!seen.insert(key).second)continue;
      if(!aut || 3628800%aut)throw runtime_error("bad stabilizer");int mult=3628800/aut;labelled+=mult;
      Orient solve(u,key);solve.visit(0,0,{});nodes+=solve.visits;int E=weight(key),A=solve.best;
      rows.push_back({show(key),to_string(E),to_string(A),to_string(mult)});hist[{E,A}]++;
      if(A+2*E>best){best=A+2*E;win=key;arcs=solve.win;}
    }
  }
  if(parents!=1365||best<183)throw runtime_error("missing parent or cyclic benchmark");
  cout<<"{\"parents\":"<<parents<<",\"ordinary_labelled\":"<<labelled<<",\"ordinary_orbits\":"<<rows.size()<<",\"valid_extensions\":"<<valid<<",\"arc_nodes\":"<<nodes<<",\"best\":"<<best<<",\"ordered_accepted\":"<<3*best<<",\"ordered_total\":1000,\"witness\":{\"ordinary\":\""<<show(win)<<"\",\"outgoing\":[";
  for(int i=0;i<10;i++){if(i)cout<<",";cout<<arcs[i];}cout<<"]},\"histogram\":[";
  bool sep=false;for(auto [k,num]:hist){if(sep)cout<<",";sep=true;cout<<"["<<k.first<<","<<k.second<<","<<num<<"]";}
  cout<<"],\"rows\":[";sep=false;for(auto r:rows){if(sep)cout<<",";sep=true;cout<<"[\""<<r[0]<<"\","<<r[1]<<","<<r[2]<<","<<r[3]<<"]";}cout<<"]}\n";
}
