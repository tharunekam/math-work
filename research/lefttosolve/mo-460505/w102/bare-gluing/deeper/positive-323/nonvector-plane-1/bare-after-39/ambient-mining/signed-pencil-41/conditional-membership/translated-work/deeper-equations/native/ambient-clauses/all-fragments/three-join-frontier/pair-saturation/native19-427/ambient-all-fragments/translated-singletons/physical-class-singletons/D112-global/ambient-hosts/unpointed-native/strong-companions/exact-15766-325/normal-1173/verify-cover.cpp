// Separate straight-line verifier. Rebuild candidates directly from positive
// and ordinary axis incidences, a ternary cap, and the signed-family catalogue.
// The only datum read for a proof node is one byte naming the mandatory group.
#include <algorithm>
#include <array>
#include <bitset>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <set>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;
constexpr int axesCount=1093,groupCount=37, familyLimit=19000;
using Axes=bitset<axesCount>;
using Families=bitset<familyLimit>;
using Triple=array<int,3>;
struct Mark{
  int host,quadrangle;
  uint64_t groups;
  array<int,4> positive{};
  array<int,9> ordinary{};
  array<int,12> twoPositiveSecants{};
  vector<Triple> signs;
  Families forbidden;
  bool erased=false;
};
vector<Mark> catalogue;
array<vector<int>,groupCount> grouped;
array<Axes,axesCount> shortConflicts;
array<Families,axesCount> longConflicts;
array<array<array<int,2>,axesCount>,axesCount> sec;
struct Selected{int mark;unsigned possible;};
struct Space{
  uint64_t groups=0;
  Axes shorts,occupied,unavailable;
  Families families;
  vector<int> shortList;
  vector<Selected> marked;
};
int addPoints(int a,int b){
  int total=0;
  for(int p=1;p<2187;p*=3)total+=((a/p%3+b/p%3)%3)*p;
  return total;
}
int neg(int a){return addPoints(a,a);}
int canonical(int a){return min(a,neg(a));}
void addShort(Space& s,int a){
  if(s.shorts.test(a))return;
  for(int b:s.shortList)for(int c:sec[a][b])s.unavailable.set(c);
  s.shortList.push_back(a);s.shorts.set(a);s.occupied.set(a);
  s.unavailable|=shortConflicts[a];s.families|=longConflicts[a];
}
bool admitGeometry(const Space& s,const Mark& m){
  if(m.erased||(m.groups&s.groups))return false;
  for(int a:m.positive)if(s.unavailable.test(a))return false;
  for(int a:m.ordinary)if(s.occupied.test(a))return false;
  for(int a:m.twoPositiveSecants)if(s.shorts.test(a))return false;
  return true;
}
unsigned options(const Mark& m,const Families& forbidden,unsigned eligible){
  unsigned result=0;
  for(unsigned k=0;k<m.signs.size();k++)if((eligible>>k)&1u){
    auto& t=m.signs[k];if(!forbidden[t[0]]&&!forbidden[t[1]]&&!forbidden[t[2]])result|=(1u<<k);
  }
  return result;
}
bool admissibleSigns(const Space& s,const Mark& m){
  if(!options(m,s.families|m.forbidden,~0u))return false;
  for(auto x:s.marked)
    if(!options(catalogue[x.mark],m.forbidden,x.possible))return false;
  return true;
}
void selectMark(Space& s,int id){
  auto& m=catalogue.at(id);
  if(!admitGeometry(s,m)||!admissibleSigns(s,m))throw runtime_error("invalid selected row");
  for(int a:m.positive)addShort(s,a);
  for(int a:m.ordinary){s.occupied.set(a);s.unavailable.set(a);}
  s.groups|=m.groups;
  for(auto& x:s.marked)x.possible=options(catalogue[x.mark],s.families,x.possible);
  s.marked.push_back({id,options(m,s.families,~0u)});
}
Space load(const char* g,const char* c,const char* t){
  ifstream geo(g),fixed(c),orient(t);
  array<int,axesCount> raw{};array<int,2187> dense{};dense.fill(-1);
  for(int a=0;a<axesCount;a++){geo>>raw[a];dense[raw[a]]=a;}
  for(int i=0;i<axesCount;i++)for(int j=0;j<i;j++){
    int u=dense.at(canonical(addPoints(raw[i],raw[j]))),v=dense.at(canonical(addPoints(raw[i],neg(raw[j]))));
    if(min(u,v)<0||u==v)throw runtime_error("invalid projective secant");
    sec[i][j]=sec[j][i]={u,v};
  }
  int n;geo>>n;vector<int> anchors(n);for(int& a:anchors)geo>>a;
  geo>>n;catalogue.resize(n);
  for(auto& m:catalogue){
    geo>>m.host>>m.quadrangle>>m.groups;int npos=0,nord=0;
    for(int i=0;i<13;i++){int a;geo>>a;
      if(m.quadrangle&(1<<i))m.positive.at(npos++)=a;else m.ordinary.at(nord++)=a;
    }
    if(npos!=4||nord!=9)throw runtime_error("bad quadrangle");
    int z=0;for(int i=0;i<4;i++)for(int j=0;j<i;j++)
      for(int x:sec[m.positive[i]][m.positive[j]])m.twoPositiveSecants[z++]=x;
  }
  Space s;fixed>>n;for(int j=0;j<n;j++){int a;fixed>>a;s.unavailable.set(a);}
  fixed>>n;for(int j=0;j<n;j++){int id;fixed>>id;catalogue.at(id).erased=true;}
  fixed>>n;for(int j=0;j<n;j++){int a,b;fixed>>a>>b;shortConflicts[a].set(b);shortConflicts[b].set(a);}
  vector<Axes> badShorts;orient>>n;if(n>familyLimit)throw runtime_error("family limit");
  badShorts.resize(n);
  for(int f=0;f<n;f++){int key,k;orient>>key>>k;while(k--){int x;orient>>x;badShorts[f].set(x);longConflicts[x].set(f);}}
  orient>>n;while(n--){int f;orient>>f;s.unavailable|=badShorts.at(f);}
  orient>>n;
  for(int j=0;j<n;j++){
    int i,h,q,num;orient>>i>>h>>q>>num;auto& m=catalogue.at(i);
    if(m.host!=h||m.quadrangle!=q||num>31)throw runtime_error("mismatched orientation");
    m.signs.resize(num);for(auto& sign:m.signs)for(int& f:sign)orient>>f;
  }
  for(int a:anchors){if(s.unavailable.test(a))throw runtime_error("forbidden fixed short");addShort(s,a);}
  for(int id=0;id<(int)catalogue.size();id++){auto& m=catalogue[id];
    for(int a:m.positive){m.forbidden|=longConflicts[a];
      for(int b:m.positive)if(shortConflicts[a].test(b))m.erased=true;}
    // The four local shorts must form a cap on their own.
    for(int a:m.twoPositiveSecants)if(find(m.positive.begin(),m.positive.end(),a)!=m.positive.end())throw runtime_error("collinear local shorts");
    for(int j=0;j<groupCount;j++)if(m.groups&(uint64_t(1)<<j))grouped[j].push_back(id);
  }
  fixed>>n;while(n--){int i;fixed>>i;selectMark(s,i);}
  if(!geo||!fixed||!orient)throw runtime_error("truncated input");
  return s;
}
struct Counts{long long nodes=0,leaves=0,signRejected=0,signedOnlyLeaves=0;size_t depth=0;};
void replay(istream& tree,const Space& current,Counts& tally){
  int g=tree.get();
  if(g<0||g>=groupCount||(current.groups&(uint64_t(1)<<g)))throw runtime_error("invalid group in tree");
  ++tally.nodes;tally.depth=max(tally.depth,current.marked.size());
  int viable=0,geometric=0;
  for(int id:grouped[g]){
    auto& m=catalogue[id];
    if(!admitGeometry(current,m))continue;
    ++geometric;
    if(!admissibleSigns(current,m)){++tally.signRejected;continue;}
    ++viable;Space child=current;selectMark(child,id);replay(tree,child,tally);
  }
  if(!viable){++tally.leaves;if(geometric)++tally.signedOnlyLeaves;}
}
int main(int argc,char** argv){
  if(argc<6)return 2;
  auto s=load(argv[1],argv[2],argv[3]);for(int j=5;j<argc;j++)selectMark(s,stoi(argv[j]));
  // Only permanently impossible rows are removed from the per-group indices.
  // All subsequent checks are carried out afresh at every visited node.
  for(auto& group:grouped)group.erase(remove_if(group.begin(),group.end(),[&](int i){return !admitGeometry(s,catalogue[i]);}),group.end());
  string action=argv[4];
  if(action.starts_with("group=")){
    int g=stoi(action.substr(6));if(g<0||g>=groupCount||(s.groups&(uint64_t(1)<<g)))return 4;
    for(int id:grouped[g])if(admissibleSigns(s,catalogue[id]))
      cout<<id<<" "<<catalogue[id].host<<" "<<catalogue[id].quadrangle<<"\n";
    return 0;
  }
  ifstream tree(argv[4],ios::binary);Counts t;replay(tree,s,t);if(tree.get()!=EOF)throw runtime_error("unconsumed branch");
  cout<<"{\"nodes\":"<<t.nodes<<",\"empty_groups\":"<<t.leaves<<",\"signed_candidate_rejections\":"<<t.signRejected
      <<",\"leaves_with_unsigned_candidate\":"<<t.signedOnlyLeaves<<",\"max_selected_marks\":"<<t.depth<<"}\n";
}

