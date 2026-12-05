// An exact dense ordinary census and arc optimization for nine uniform colours.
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
  int index[9][9][9]{};vector<array<int,3>> triple;
  Universe(){for(int k=2;k<9;k++)for(int j=1;j<k;j++)for(int i=0;i<j;i++){
    int off=triple.size();array<int,3> a={i,j,k};triple.push_back(a);
    do{index[a[0]][a[1]][a[2]]=off;}while(next_permutation(a.begin(),a.end()));
  }}
  Mask bit(int i,int j,int k)const{return Mask(1)<<index[i][j][k];}
  pair<Mask,int> canonical(Mask g) const {
    array<array<int,9>,9> joint{};array<pair<array<int,9>,int>,9> order;
    for(Mask t=g;t;t&=t-1){auto[i,j,k]=triple[low(t)];
      for(auto [a,b]:{pair{i,j},pair{i,k},pair{j,k}}){joint[a][b]++;joint[b][a]++;}}
    for(int i=0;i<9;i++){auto sig=joint[i];sort(sig.begin(),sig.end());order[i]={sig,i};}
    sort(order.begin(),order.end());array<int,9> names{};Mask key=~Mask(0);int aut=0;
    auto visit=[&](auto&& rec,int first)->void{
      if(first==9){Mask m=0;for(Mask t=g;t;t&=t-1){auto[a,b,c]=triple[low(t)];m|=bit(names[a],names[b],names[c]);}
        if(m<key){key=m;aut=1;}else if(m==key)aut++;return;}
      int end=first+1;while(end<9&&order[end].first==order[first].first)end++;
      do{for(int i=first;i<end;i++)names[order[i].second]=i;rec(rec,end);}
      while(next_permutation(order.begin()+first,order.begin()+end));
    };
    visit(visit,0);return {key,aut};
  }
};
struct Orient {
  const Universe& u;Mask f;int upper[9][512]{},best=-1; long long visits=0;
  vector<int> options[9];array<int,9> chosen{},win{};
  Orient(const Universe& u,Mask f):u(u),f(f){
    for(int i=0;i<9;i++)for(int set=0;set<512;set++){
      if(set&(1<<i))continue;
      bool ok=true;
      for(int j=0;j<9;j++)if(set&(1<<j))for(int k=j+1;k<9;k++)
        if((set&(1<<k))&&(f&u.bit(i,j,k)))ok=false;
      if(ok)options[i].push_back(set);
    }
    for(int i=0;i<9;i++){
      sort(options[i].begin(),options[i].end(),[](int a,int b){return popcount(unsigned(a))>popcount(unsigned(b));});
      for(int ban=0;ban<512;ban++)for(int set:options[i])if(!(set&ban)){
        upper[i][ban]=popcount(unsigned(set));break;}
    }
  }
  void visit(int i,int count,array<int,9> ban){
    visits++;int bound=count;
    for(int j=i;j<9;j++)bound+=upper[j][ban[j]];
    if(bound<=best)return;
    if(i==9){best=count;win=chosen;return;}
    for(int set:options[i])if(!(ban[i]&set)){
      auto next=ban;for(int j=i+1;j<9;j++)if(set&(1<<j))next[j]|=1<<i;
      chosen[i]=set;visit(i+1,count+popcount(unsigned(set)),next);
    }
  }
};

// Enumerate graph links by their missing pairs. A missing pair must hit the
// triangle induced by each ordinary parent triple. Branch on its first chosen
// missing edge and force its earlier alternatives present to prevent duplicates.
constexpr unsigned allPairs=(1u<<28)-1;
struct Links{
  vector<unsigned> obstructions;int cap;vector<unsigned> links;
  Links(const Universe& u,Mask g,int oldEdges):cap(oldEdges+28-52){
    int p[8][8]{},id=0;for(int j=1;j<8;j++)for(int i=0;i<j;i++)p[i][j]=p[j][i]=id++;
    for(Mask t=g;t;t&=t-1){auto[i,j,k]=u.triple[low(t)];obstructions.push_back((1u<<p[i][j])|(1u<<p[i][k])|(1u<<p[j][k]));}
  }
  void complete(unsigned absent,unsigned free,int left){
    links.push_back(allPairs^absent);if(!left)return;
    while(free){unsigned b=free&-free;free^=b;complete(absent|b,free,left-1);}
  }
  void enumerate(unsigned absent,unsigned present){
    int size=popcount(absent);if(size>cap)return;
    unsigned branch=0;int least=4;
    for(unsigned q:obstructions)if(!(q&absent)){
      unsigned choices=q&~present;int n=popcount(choices);if(!n)return;
      if(n<least){least=n;branch=choices;}
    }
    if(!branch){complete(absent,allPairs&~(absent|present),cap-size);return;}
    while(branch){unsigned b=branch&-branch;branch^=b;enumerate(absent|b,present);present|=b;}
  }
};
int main(){
  Universe u;set<Mask> seen;map<pair<int,int>,int> hist;vector<array<string,4>> rows;
  int best=-1,parents=0;long long labelled=0,valid=0,nodes=0;Mask win=0;array<int,9> arcs{};
  uint64_t parent;int e,a;
  // For the extended catalogue, any ordinary E>=52 has an eight-deletion of size >=35.
  // The equal (3,3,3) cyclic partition gives score 135. Since A<=36, E>=50.
  // A seven-subset has >=ceil(35*50/84)=21 edges, hence A<=17+15=32.
  // Thus E>=52; an eight-deletion has >=ceil(6*52/9)=35 edges, hence A<=22+8=30.
  // Thus E>=53, and a richest eight-parent has >=ceil(6*53/9)=36 edges.
  while(cin>>parent>>e>>a){if(e<35)continue;parents++;
    Links search(u,parent,e);search.enumerate(0,0);
    for(unsigned link:search.links){valid++;Mask g=Mask(parent)|(Mask(link)<<56);
      auto [key,aut]=u.canonical(g);if(!seen.insert(key).second)continue;
      if(!aut || 362880%aut)throw runtime_error("bad stabilizer");int mult=362880/aut;labelled+=mult;
      Orient solve(u,key);solve.visit(0,0,{});nodes+=solve.visits;int E=weight(key),A=solve.best;
      rows.push_back({show(key),to_string(E),to_string(A),to_string(mult)});hist[{E,A}]++;
      if(A+2*E>best){best=A+2*E;win=key;arcs=solve.win;}
    }
  }
  if(parents!=349||best<135)throw runtime_error("missing parent or cyclic benchmark");
  cout<<"{\"parents\":"<<parents<<",\"ordinary_labelled\":"<<labelled<<",\"ordinary_orbits\":"<<rows.size()<<",\"valid_extensions\":"<<valid<<",\"arc_nodes\":"<<nodes<<",\"best\":"<<best<<",\"ordered_accepted\":"<<3*best<<",\"ordered_total\":729,\"witness\":{\"ordinary\":\""<<show(win)<<"\",\"outgoing\":[";
  for(int i=0;i<9;i++){if(i)cout<<",";cout<<arcs[i];}cout<<"]},\"histogram\":[";
  bool sep=false;for(auto [k,num]:hist){if(sep)cout<<",";sep=true;cout<<"["<<k.first<<","<<k.second<<","<<num<<"]";}
  cout<<"],\"rows\":[";sep=false;for(auto r:rows){if(sep)cout<<",";sep=true;cout<<"[\""<<r[0]<<"\","<<r[1]<<","<<r[2]<<","<<r[3]<<"]";}cout<<"]}\n";
}
