#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <map>
#include <set>
#include <stdexcept>
#include <string>
#include <vector>

using Mask = std::uint16_t;
using Shape = std::array<Mask,16>;
constexpr int all = (1<<11)-1;
static Mask rotations[2048][11], allowed[2048][2048];
static int relativeMemo[2048][2048];

static void initialize() {
  for (int m=0;m<=all;m++) {
    rotations[m][0]=m;
    for (int j=1;j<11;j++) rotations[m][j]=(rotations[m][j-1]<<1 & all)|(rotations[m][j-1]>>10);
    Mask forbid[11]{};
    for (int d=0;d<11;d++) for (int j=0;j<11;j++) if (rotations[m][d] & 1<<j) forbid[j] |= 1<<d;
    allowed[m][0]=all;
    for (unsigned u=1;u<=all;u++) allowed[m][u]=allowed[m][u&(u-1)] & ~forbid[std::countr_zero(u)];
  }
  for (auto& row:relativeMemo) std::fill(std::begin(row),std::end(row),-2);
}
static int relative(Mask a,Mask b) {
  int &cache=relativeMemo[a][b];
  if(cache!=-2) return cache;
  int used=0;
  for(unsigned s=a;s;s&=s-1) for(unsigned t=b;t;t&=t-1) {
    int bit=1<<((11+std::countr_zero(t)-std::countr_zero(s))%11);
    if(used&bit) return cache=-1;
    used|=bit;
  }
  return cache=used;
}
static Mask normalized(Mask m,int scale) {
  Mask mul=0;
  for(unsigned r=m;r;r&=r-1) mul|=1<<((std::countr_zero(r)*scale)%11);
  return *std::min_element(rotations[mul],rotations[mul]+11);
}
static std::vector<Shape> profiles(const std::array<int,16>& cell,int columns) {
  std::vector<Shape> output;
  auto emit=[&](Mask triple,std::vector<int> doubles) {
    do {
      Shape shape{};int d=0;
      for(int b=0;b<columns;b++){
        if(cell[b]==1) shape[b]=1;
        if(cell[b]==2) shape[b]=1|(1<<doubles.at(d++));
        if(cell[b]==3) shape[b]=triple;
      }
      output.push_back(shape);
    }while(std::next_permutation(doubles.begin(),doubles.end()));
  };
  if(std::find(cell.begin(),cell.end(),3)==cell.end()){emit(0,{1,2,3,4,5});return output;}
  std::set<std::array<int,3>> seen;
  for(int a=1;a<11;a++)for(int b=1;b<a;b++){
    const std::array<int,3> t{0,b,a};
    std::set<int> diffs;
    for(auto d:{a,b,a-b})diffs.insert(std::min(d,11-d));
    if(diffs.size()!=3)continue;
    std::array<int,3> key{11,11,11};
    for(auto base:t){
      std::array<int,3> u{};for(int i=0;i<3;i++)u[i]=(t[i]+11-base)%11;
      std::sort(u.begin(),u.end());key=std::min(key,u);
    }
    if(!seen.insert(key).second)continue;
    std::vector<int> doubles;for(int i=1;i<=5;i++)if(!diffs.count(i))doubles.push_back(i);
    emit(1|(1<<key[1])|(1<<key[2]),doubles);
  }
  return output;
}
// A pair of point rows must tile all eleven residues. Singleton rectangles
// fill any unused places, so only the larger rectangles constrain feasibility.
static bool translatesDisjoint(const std::vector<Mask>& rectangles,int level,Mask used){
  if(level==static_cast<int>(rectangles.size()))return true;
  Mask shape=rectangles[level];Mask valid=allowed[shape][used];
  for(unsigned z=valid;z;z&=z-1){
    int offset=std::countr_zero(z);
    if(translatesDisjoint(rectangles,level+1,used|rotations[shape][offset]))return true;
  }
  return false;
}
static bool pairFeasible(const Shape& a,const Shape& b,int columns){
  static std::map<std::vector<Mask>,bool> saved;
  std::vector<Mask> rect;
  for(int c=0;c<columns;c++)if(a[c]&&b[c]){
    int q=relative(a[c],b[c]);if(q<0)return false;
    if(std::popcount(static_cast<unsigned>(q))>1)rect.push_back(*std::min_element(rotations[q],rotations[q]+11));
  }
  if(rect.size()<2)return true;
  std::sort(rect.begin(),rect.end(),[](Mask x,Mask y){int dx=std::popcount(x),dy=std::popcount(y);return dx==dy?x<y:dx>dy;});
  if(auto it=saved.find(rect);it!=saved.end())return it->second;
  bool yes=translatesDisjoint(rect,1,rect[0]);saved.emplace(rect,yes);return yes;
}
struct Neighbor{int layer,shape,offset;};
struct Row{std::array<Neighbor,6> data{};int size=0;};
struct Solver{
  int index,layers,columns,first,second;
  std::array<std::array<int,16>,6> cell{},origin{};
  std::array<std::vector<Shape>,6> options;
  std::array<std::array<std::vector<std::vector<bool>>,6>,6> compatibleProfiles;
  void buildCompatibility(){
    for(int i=0;i<layers;i++)for(int j=i+1;j<layers;j++){
      auto &forward=compatibleProfiles[i][j],&reverse=compatibleProfiles[j][i];
      forward.assign(options[i].size(),std::vector<bool>(options[j].size()));
      reverse.assign(options[j].size(),std::vector<bool>(options[i].size()));
      for(int u=0;u<static_cast<int>(options[i].size());u++)
        for(int v=0;v<static_cast<int>(options[j].size());v++)
          reverse[v][u]=forward[u][v]=pairFeasible(options[i][u],options[j][v],columns);
    }
  }
  std::array<int,6> order{},choice{};
  std::uint64_t nodes=0;
  std::array<std::uint64_t,7> reached{},rowSteps{};
  std::vector<std::vector<int>> answer;
  Solver(int id,int n,int c,int f,int s):index(id),layers(n),columns(c),first(f),second(s){}
  int pairScore(int i,int j) const{
    int out=0;for(int b=0;b<columns;b++){int a=cell[i][b]*cell[j][b];out+=a*a;}return out;
  }
  void run(){
    if(layers>6||columns>16)throw std::runtime_error("input size");
    for(int i=0;i<layers;i++)options[i]=profiles(cell[i],columns);
    buildCompatibility();
    order[0]=first;order[1]=second;
    for(int level=2;level<layers;level++){
      int best=-1,bestScore=-1;
      for(int i=0;i<layers;i++)if(std::find(order.begin(),order.begin()+level,i)==order.begin()+level){
        int score=0;for(int j=0;j<level;j++)score+=pairScore(i,order[j]);
        if(score>bestScore){bestScore=score;best=i;}
      }
      order[level]=best;
    }
    std::set<Shape> seen;
    for(int k=0;k<(int)options[first].size()&&answer.empty();k++){
      Shape initial{};for(int b=0;b<columns;b++)initial[b]=normalized(options[first][k][b],1);
      if(seen.count(initial))continue;
      for(int lambda=1;lambda<11;lambda++){
        Shape s{};for(int b=0;b<columns;b++)s[b]=normalized(options[first][k][b],lambda);
        seen.insert(s);
      }
      choice[first]=k;search(1);
    }
  }
  void search(int level){
    reached[level]++;
    if(level==layers){verify();return;}
    int layer=order[level];
    for(int s=0;s<(int)options[layer].size()&&answer.empty();s++){
      bool compatible=true;
      for(int t=0;t<level;t++){
        int previous=order[t];
        if(!compatibleProfiles[layer][previous][s][choice[previous]]){compatible=false;break;}
      }
      if(!compatible)continue;
      choice[layer]=s;std::array<Row,16> vars{};int left=0;bool feasible=true;
      for(int b=0;b<columns&&feasible;b++)if(options[layer][s][b]){
        auto &v=vars[b];
        for(int t=0;t<level;t++){
          int i=order[t];if(!cell[i][b])continue;
          int m=relative(options[i][choice[i]][b],options[layer][s][b]);
          if(m<0){feasible=false;break;}
          v.data[v.size++]={i,m,origin[i][b]};
        }
        if(v.size)left|=1<<b;
      }
      if(!feasible)continue;
      origin[layer].fill(0);std::array<Mask,6> used{};
      // Translating this point orbit changes all of its offsets together.
      // Previously empty column orbits can still be translated independently.
      if(left){
        int anchor=std::countr_zero(static_cast<unsigned>(left));
        for(int k=0;k<vars[anchor].size;k++){
          const auto& n=vars[anchor].data[k];
          used[n.layer]=rotations[n.shape][(11-n.offset)%11];
        }
        left ^= 1 << anchor;
      }
      place(level,left,vars,used);
    }
  }
  void place(int level,unsigned left,const std::array<Row,16>& vars,std::array<Mask,6>& used){
    nodes++;rowSteps[level]++;
    if(!left){search(level+1);return;}
    int best=-1,bestSize=12;unsigned possible=0;
    for(unsigned bits=left;bits;bits&=bits-1){
      const int b=std::countr_zero(bits);const auto &r=vars[b];unsigned mask=all;
      for(int k=0;k<r.size;k++){const auto &e=r.data[k];mask&=rotations[allowed[e.shape][used[e.layer]]][e.offset];}
      if(!mask)return;
      const int size=std::popcount(mask);
      if(size<bestSize){best=b;bestSize=size;possible=mask;}
    }
    const auto &r=vars[best];
    for(unsigned z=possible;z&&answer.empty();z&=z-1){
      const int t=std::countr_zero(z);origin[order[level]][best]=t;
      for(int k=0;k<r.size;k++){const auto &e=r.data[k];used[e.layer]^=rotations[e.shape][(11+t-e.offset)%11];}
      place(level,left^(1<<best),vars,used);
      for(int k=0;k<r.size;k++){const auto &e=r.data[k];used[e.layer]^=rotations[e.shape][(11+t-e.offset)%11];}
    }
  }
  void verify(){
    answer.resize(columns);
    for(int b=0;b<columns;b++)for(int i=0;i<layers;i++)
      for(unsigned v=options[i][choice[i]][b];v;v&=v-1)answer[b].push_back(11*i+(std::countr_zero(v)+origin[i][b])%11);
    int pts=11*layers;std::vector<int> seen(pts*pts);
    for(const auto &row:answer)for(int t=0;t<11;t++){
      if((int)row.size()!=layers)throw std::runtime_error("base block size");
      for(const int a:row)for(const int b:row){auto move=[t](int x){return x-x%11+(x+t)%11;};seen[pts*move(a)+move(b)]++;}
    }
    for(int i=0;i<pts;i++)for(int j=0;j<pts;j++)if(seen[pts*i+j]!=(i==j?(pts-1)/(layers-1):1))throw std::runtime_error("physical pair count");
  }
  template<class T> static void list(const T& a,int n){
    std::cout<<"[";for(int i=0;i<n;i++){if(i)std::cout<<",";std::cout<<a[i];}std::cout<<"]";
  }
  void print()const{
    std::cout<<"{\"index\":"<<index<<",\"nodes\":"<<nodes<<",\"order\":";list(order,layers);
    std::cout<<",\"layers\":";list(reached,layers+1);std::cout<<",\"rows\":";list(rowSteps,layers+1);
    if(!answer.empty()){std::cout<<",\"blocks\":[";for(size_t k=0;k<answer.size();k++){if(k)std::cout<<",";list(answer[k],answer[k].size());}std::cout<<"]";}
    std::cout<<"}"<<std::endl;
  }
};
int main(int argc,char**argv){
  const int low=argc>1?std::atoi(argv[1]):0,high=argc>2?std::atoi(argv[2]):2147483647;
  initialize();int index,layers,columns,first,second,number=0;
  while(std::cin>>index>>layers>>columns>>first>>second){
    Solver s(index,layers,columns,first,second);
    for(int i=0;i<layers;i++)for(int j=0;j<columns;j++)if(!(std::cin>>s.cell[i][j]))return 2;
    if(number>=low&&number<high){s.run();s.print();if(!s.answer.empty())return 0;}
    if(++number>=high)break;
  }
}
