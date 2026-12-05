// Minimum non-dyadic/ternary determinant search for actual edge versus triangle restrictions.
// Input: connected, unlabeled graph6 row graphs produced by nauty geng -c v r:r.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

using Mask = std::uint64_t;
using Face = unsigned;
constexpr int maxrank = 12;

struct Column {
  Face triangle{};
  unsigned rows{};
  std::array<int,maxrank> sign{};
};

class Board {
 public:
  int s=0,v=0;
  std::array<Face,maxrank> edges{};
  std::array<int,12> degree{};
  std::vector<Column> columns;
  std::array<Mask,maxrank> row{};
  std::array<Mask,12> vertex{},sink{};
  Mask full=0;
  std::uint64_t visits=0,determinants=0,exceptional=0;
  std::array<std::uint64_t,32> histogram{};

  explicit Board(const std::string& line) {
    v=line.at(0)-63; if(v>10||v<1)throw std::runtime_error("unsupported order");
    int bit=0;
    for(int j=1;j<v;j++)for(int i=0;i<j;i++,bit++){
      if(!((line.at(1+bit/6)-63)&(1<<(5-bit%6))))continue;
      if(s>=maxrank)throw std::runtime_error("too many graph edges");
      edges[s++]=(1u<<i)|(1u<<j);degree[i]++;degree[j]++;
    }
    for(int i=0;i<v;i++)for(int j=0;j<i;j++)for(int k=0;k<j;k++){
      Column c; c.triangle=(1u<<i)|(1u<<j)|(1u<<k);
      for(int r=0;r<s;r++)if((c.triangle&edges[r])==edges[r]){
        unsigned removed=edges[r]^c.triangle;
        c.rows|=1u<<r;
        c.sign[r]=(std::popcount(edges[r]&(removed-1))&1)?-1:1;
      }
      int hits=std::popcount(c.rows);
      if(hits<2)continue;
      if(columns.size()>=63)throw std::runtime_error("column mask too large");
      Mask tag=Mask{1}<<columns.size();
      unsigned wedgeEnds=0;
      for(unsigned b=c.rows;b;b&=b-1){
        int r=std::countr_zero(b);
        row[r]|=tag;wedgeEnds^=edges[r];
      }
      for(unsigned b=c.triangle;b;b&=b-1)vertex[std::countr_zero(b)]|=tag;
      for(unsigned b=wedgeEnds;b;b&=b-1)sink[std::countr_zero(b)]|=tag;
      if(hits==3)full|=tag;
      columns.push_back(c);
    }
  }

  long long determinant(Mask chosen) const {
    long long a[maxrank][maxrank]{};
    int j=0;
    for(Mask b=chosen;b;b&=b-1,j++){
      auto& c=columns[std::countr_zero(b)];
      for(int r=0;r<s;r++)a[r][j]=c.sign[r];
    }
    long long prior=1,sign=1;
    for(int i=0;i+1<s;i++){
      int p=i;while(p<s&&!a[p][i])p++;
      if(p==s)return 0;
      if(p!=i){std::swap(a[i],a[p]);sign=-sign;}
      long long pivot=a[i][i];
      for(int r=i+1;r<s;r++)for(int k=i+1;k<s;k++){
        long long n=pivot*a[r][k]-a[r][i]*a[i][k];
        if(n%prior)throw std::runtime_error("nonexact Bareiss division");
        a[r][k]=n/prior;
      }
      prior=pivot;
    }
    return sign*a[s-1][s-1];
  }

  static int find(std::array<int,64>& parent,int i) {
    while(parent[i]!=i){parent[i]=parent[parent[i]];i=parent[i];}
    return i;
  }

  bool wedge_forest(Mask chosen) const {
    std::array<int,64> p{};
    for(int i=0;i<s;i++)p[i]=i;
    for(Mask b=chosen&~full;b;b&=b-1){
      unsigned pair=columns[std::countr_zero(b)].rows;
      int u=find(p,std::countr_zero(pair)),w=find(p,std::countr_zero(pair&(pair-1)));
      if(u==w)return false;
      p[u]=w;
    }
    return true;
  }

  bool double_row_forest(Mask chosen) const {
    std::array<int,64> p{};
    for(std::size_t i=0;i<columns.size();i++)p[i]=int(i);
    for(int r=0;r<s;r++){
      Mask pair=chosen&row[r];
      if(std::popcount(pair)!=2)continue;
      int u=find(p,std::countr_zero(pair)),w=find(p,std::countr_zero(pair&(pair-1)));
      if(u==w)return false;
      p[u]=w;
    }
    return true;
  }

  void visit(Mask chosen,Mask avail) {
    visits++;
    int size=std::popcount(chosen),left=s-size;
    if(left<0||std::popcount(avail)<left)return;
    int tri=std::popcount(chosen&full);
    if(tri>s-v||std::popcount((chosen|avail)&full)<2)return;
    // t full triangles give 2s+t incidences. A cold vertex permits degree 2 only.
    unsigned hot=0;
    int high=0,maxval=0;
    for(int r=0;r<s;r++){
      int d=std::popcount(chosen&row[r]);
      if(d>2){hot|=edges[r];high++;}
      maxval=std::max(maxval,d);
    }
    int extra=0;
    std::array<int,12> excess{};
    for(int i=0;i<v;i++){
      int minD=1+int((hot>>i)&1);
      excess[i]=std::max(minD,std::popcount(chosen&vertex[i])-degree[i]);
      extra+=excess[i]-1;
    }
    if(extra>s-v)return;
    const int spare=s-v-extra;
    // Every selected two-entry column is in an ordinary forest after forgetting signs.
    if(!wedge_forest(chosen))return;
    Mask next=0;
    int low=0,highBound=0,bestSavings=-1,bestWidth=1000;
    bool feasible=true;
    auto constraint=[&](Mask set,int totalMin,int totalMax){
      if(!feasible)return;
      int used=std::popcount(chosen&set);
      Mask free=set&avail;
      int width=std::popcount(free);
      int lo=std::max({0,totalMin-used,left-std::popcount(avail&~set)});
      int hi=std::min({width,totalMax-used,left});
      if(lo>hi){feasible=false;return;}
      if(!width)return;
      // Only the split order uses this heuristic, never a rejection.
      int savings=width-(hi-lo);
      if(savings>bestSavings || (savings==bestSavings&&width<bestWidth)){
        next=free;low=lo;highBound=hi;bestSavings=savings;bestWidth=width;
      }
    };
    for(int r=0;r<s;r++){
      unsigned need=edges[r]&~hot;
      int allowed=std::popcount(need)<=spare?2+s-v:2;
      // Some non-hot endpoints have already used their surplus through other triangles.
      unsigned alreadyPaid=0;
      for(unsigned b=need;b;b&=b-1)if(excess[std::countr_zero(b)]>=2)alreadyPaid|=b&-b;
      if(std::popcount(need&~alreadyPaid)<=spare)allowed=2+s-v;
      constraint(row[r],2,allowed);
    }
    for(int i=0;i<v;i++){
      constraint(vertex[i],degree[i]+1+int((hot>>i)&1),degree[i]+excess[i]+spare);
      constraint(sink[i],2,2+2*(excess[i]+spare-1));
    }
    constraint(full,2,s-v);
    if(!feasible)return;
    if(left==0){
      if(high<2 && maxval<5)return;
      if(!double_row_forest(chosen))return;
      long long d=std::llabs(determinant(chosen));
      if(d>=32)throw std::runtime_error("unexpected determinant");
      histogram[d]++;determinants++;
      long long bad=d;
      if(bad){
        while(bad%2==0)bad/=2;
        while(bad%3==0)bad/=3;
      }
      if(bad>1){
        exceptional++;
        if(exceptional<=4){
          std::cout<<"EXCEPTION "<<d<<" rows";
          for(int i=0;i<s;i++)std::cout<<" "<<edges[i];
          std::cout<<" triangles";
          for(Mask b=chosen;b;b&=b-1)std::cout<<" "<<columns[std::countr_zero(b)].triangle;
          std::cout<<"\n";
        }
      }
      return;
    }
    if(!next)next=avail,low=highBound=left;
    // Enumerate all subsets of 'next' of cardinality in [low,highBound].
    auto branch=[&](auto&& self,Mask rem,Mask take,int count)->void{
      if(count>highBound||count+std::popcount(rem)<low)return;
      if(!rem||count==highBound){visit(chosen|take,avail&~next);return;}
      if(count+std::popcount(rem)==low){visit(chosen|take|rem,avail&~next);return;}
      Mask x=rem&-rem;
      self(self,rem^x,take|x,count+1);
      self(self,rem^x,take,count);
    };
    branch(branch,next,0,0);
  }

  void run(){
    if(std::popcount(full)<2 || v>s-2)return;
    visit(0,(Mask{1}<<columns.size())-1);
  }
};

int main(int argc,char** argv){
  unsigned part=argc>1?std::stoul(argv[1]):0, parts=argc>2?std::stoul(argv[2]):1;
  std::uint64_t graphs=0,visits=0,dets=0,bad=0;
  std::array<std::uint64_t,32> hist{};
  std::string line;
  while(std::getline(std::cin,line)){
    if(line.empty())continue;
    if(graphs++%parts!=part)continue;
    Board b(line);b.run();visits+=b.visits;dets+=b.determinants;bad+=b.exceptional;
    for(int i=0;i<32;i++)hist[i]+=b.histogram[i];
  }
  std::cout<<"graphs "<<graphs<<" visits "<<visits<<" determinants "<<dets<<" exceptions "<<bad<<" hist";
  for(int i=0;i<32;i++)if(hist[i])std::cout<<" "<<i<<":"<<hist[i];
  std::cout<<"\n";
  return bad!=0;
}
