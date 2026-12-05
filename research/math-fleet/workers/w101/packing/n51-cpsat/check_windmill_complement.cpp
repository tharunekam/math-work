#include <array>
#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>
#include <stdexcept>
using std::uint64_t;
struct Box {int k,x,y,w,h;};
using Row = std::array<signed char,48>;
struct Board {
  int side,n,first; std::vector<int> label; std::vector<__uint128_t> sums;
  std::array<Row,24> levels{}, lengths{}; std::vector<Box> witness;
  uint64_t nodes=0;
  Board(std::vector<int> ks,int s,int corner):side(s),n(ks.size()),first(corner),label(ks),sums(1<<n) {
    if(side>126 || n>22) throw std::invalid_argument("unsupported board");
    sums[0]=1;
    for(int mask=1;mask<1<<n;mask++){const int i=__builtin_ctz(mask),k=label[i];const auto z=sums[mask&(mask-1)];sums[mask]=z|(z<<k)|(z<<(k+1));}
    lengths[0][0]=side;
  }
  bool possible(int mask,int l) const {return (sums[mask]>>l)&1;}
  bool dfs(int depth,int count,int mask) {
    if(!mask)return true;
    nodes++;
    auto &h=levels[depth], &w=lengths[depth], &nh=levels[depth+1], &nw=lengths[depth+1];
    int y=side,x=0,index=-1,pos=0;
    for(int i=0;i<count;i++) {
      if(!possible(mask,side-h[i]))return false;
      if(h[i]<y){y=h[i];x=pos;index=i;}pos+=w[i];
    }
    for(int i=0;i<count;i++){const int row=h[i];if(row==side)continue;int span=0;
      for(int j=0;j<count;j++){if(h[j]<=row)span+=w[j];else if(span){if(!possible(mask,span))return false;span=0;}}
      if(span&&!possible(mask,span))return false;
    }
    for(int rest=mask;rest;rest&=rest-1) {
      const int i=__builtin_ctz(rest),k=label[i],rem=mask^(1<<i);
      if(depth==0&&k!=first)continue;
      for(int o=0;o<(depth==0?1:2);o++){
        const int a=k+o,b=k+1-o,top=y+b;
        if(a>w[index]||top>side)continue;
        if(((x+a==side&&y==0)||(x==0&&top==side)||(x+a==side&&top==side))&&k>first)continue;
        if(!possible(rem,w[index]-a)||!possible(rem,side-top))continue;
        int t=0;
        auto append=[&](int ht,int span){if(t>0&&nh[t-1]==ht)nw[t-1]+=span;else{nh[t]=ht;nw[t]=span;t++;}};
        for(int j=0;j<count;j++){if(j==index){append(top,a);if(a<w[index])append(y,w[index]-a);}else append(h[j],w[j]);}
        witness.push_back({k,x,y,a,b});
        if(dfs(depth+1,t,rem))return true;
        witness.pop_back();
      }
    }return false;
  }
  void run(){bool ok=dfs(0,1,(1<<n)-1);std::cout<<"root="<<first<<" nodes="<<nodes<<" found="<<ok;
    for(auto b:witness)std::cout<<" ["<<b.k<<","<<b.x<<","<<b.y<<","<<b.w<<","<<b.h<<"]";
    std::cout<<std::endl;}
};
int main(int argc,char**argv){
 if(argc!=2)return 2;
 std::vector<int> ks={1,2,7,13,14,18,21,26,27,30,31,35,36,37,40,41,42,45};
 int k=std::stoi(argv[1]);
 if(k==0){Board({2,3,4,5,6,7,9},16,9).run();return 0;}
 if(std::find(ks.begin(),ks.end(),k)==ks.end())return 2;
 Board(ks,126,k).run();
}
