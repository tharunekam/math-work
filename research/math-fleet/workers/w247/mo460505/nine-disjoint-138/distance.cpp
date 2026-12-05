#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <vector>
using namespace std;
using Word = uint64_t;
using Bits = array<Word,2>;
using Removed = array<Word,3>;
struct Candidate { Bits points{}, gaps{}; Removed removed{}; };
int budget, owner[67][67], gapIndex[67][67];
vector<Candidate> candidates;
vector<vector<int>> byGap;
array<int,6> current{};
vector<Bits> chosen;
unsigned long long nodes=0;
const Word ONE=1;
template<size_t n> int weight(const array<Word,n>& a) {
  int out=0; for(Word x:a) out+=popcount(x); return out;
}
template<size_t n> void insertBit(array<Word,n>& a,int i) { a[i/64] |= ONE<<(i%64); }
template<size_t n> bool has(const array<Word,n>& a,int i) {return (a[i/64]>>(i%64))&1;}
int combined(const Removed& a,const Removed& b) {
  return popcount(a[0]|b[0])+popcount(a[1]|b[1])+popcount(a[2]|b[2]);
}
bool compatible(const Bits& points) {
  for (const auto& q:chosen) if(popcount(points[0]&q[0])+popcount(points[1]&q[1])>=2)return false;
  return true;
}
void enumerate(int start,int depth,Candidate partial) {
  if(depth==6){
    if(!partial.gaps[0]&&!partial.gaps[1])return;
    const int id=candidates.size();
    candidates.push_back(partial);
    for(int w=0;w<2;w++){Word bits=partial.gaps[w];while(bits){int j=countr_zero(bits);byGap[64*w+j].push_back(id);bits&=bits-1;}}
    return;
  }
  for(int x=start;x+5-depth<=66;x++){
    Candidate next=partial;
    bool ok=true;
    for(int i=0;i<depth;i++){
      int y=current[i],r=owner[x][y];
      if(r==-2){ok=false;break;}
      if(r==-1)insertBit(next.gaps,gapIndex[x][y]);else insertBit(next.removed,r);
    }
    if(!ok||weight(next.removed)>budget)continue;
    current[depth]=x;
    insertBit(next.points,x-1);
    enumerate(x+1,depth+1,next);
  }
}
bool solve(const Bits& left,const Removed& removed) {
  nodes++;
  const int lft=weight(left);
  if(!lft)return true;
  const int slots=5+budget-static_cast<int>(chosen.size());
  if(slots<=0)return false;
  vector<int> best;
  bool first=true;
  vector<int> options;
  for(int i=0;i<75;i++)if(has(left,i)){
    options.clear();
    for(int id:byGap[i]){
      const auto& c=candidates[id];
      if((c.gaps[0]&~left[0])||(c.gaps[1]&~left[1]))continue;
      if(weight(c.gaps)+(slots-1)*15<lft)continue;
      if(combined(removed,c.removed)>budget||!compatible(c.points))continue;
      options.push_back(id);
      if(!first&&options.size()>=best.size())break;
    }
    if(options.empty())return false;
    if(first||options.size()<best.size()){best=options;first=false;}
  }
  for(int id:best){
    const auto& c=candidates[id];
    const Removed more{removed[0]|c.removed[0],removed[1]|c.removed[1],removed[2]|c.removed[2]};
    chosen.push_back(c.points);
    if(solve({left[0]^c.gaps[0],left[1]^c.gaps[1]},more))return true;
    chosen.pop_back();
  }
  return false;
}
int main(int argc,char** argv) {
  if(argc!=2)return 2;
  budget=atoi(argv[1]);
  if(budget<0||budget>20)return 2;
  for(auto& a:owner)fill(begin(a),end(a),-1);
  for(int row=0;row<138;row++){
    int fixed; array<int,6> xs;
    if(!(cin>>fixed))return 2;
    for(auto& x:xs)if(!(cin>>x)||x<1||x>66)return 2;
    for(int i=0;i<6;i++)for(int j=0;j<i;j++){
      int a=xs[i],b=xs[j];if(a==b||owner[a][b]!=-1)return 2;
      owner[a][b]=owner[b][a]=fixed?-2:row;
    }
  }
  int gaps=0;
  for(int x=1;x<=66;x++)for(int y=x+1;y<=66;y++)if(owner[x][y]==-1)gapIndex[x][y]=gapIndex[y][x]=gaps++;
  if(gaps!=75)return 2;
  byGap.resize(gaps);
  enumerate(1,0,{});
  cout<<"candidate rows "<<candidates.size()<<endl;
  const bool cover=solve({~Word(0),(ONE<<11)-1},{});
  cout<<"budget "<<budget<<" covering relaxation "<<cover<<" nodes "<<nodes<<endl;
  if(cover){
    for(auto& bits:chosen){for(int i=0;i<66;i++)if(has(bits,i))cout<<i+1<<" ";cout<<"\n";}
  }
  return cover?1:0;
}
