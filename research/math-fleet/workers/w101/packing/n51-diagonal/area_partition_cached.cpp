#include <algorithm>
#include <array>
#include <bit>
#include <bitset>
#include <cstdint>
#include <iostream>
#include <vector>
#include <string>

using M=std::uint64_t;
constexpr int cap=176;
struct Row {
  std::array<M,3> a{};
  bool same(const Row& b)const{return a==b.a;}
  static M low(int n){return n==64?~M{0}:((M{1}<<n)-1);}
  void toggle(int l,int r){
    int first=l/64,last=(r-1)/64;
    for(int b=first;b<=last;++b){
      int lo=std::max(0,l-64*b),hi=std::min(64,r-64*b);
      a[b]^=low(hi)&~low(lo);
    }
  }
  bool bit(int x)const{return (a[x/64]>>(x%64))&1;}
  int extent(int x,int dir)const{
    int b=x/64,off=x%64,n;
    if(dir>0){
      n=std::countr_one(a[b]>>off);
      if(n==64-off && b<2){++b;int m=std::countr_one(a[b]);n+=m;if(m==64&&b<2)n+=std::countr_one(a[b+1]);}
    }else{
      n=std::countl_one(a[b]<<(63-off));
      if(n==off+1 && b>0){--b;int m=std::countl_one(a[b]);n+=m;if(m==64&&b>0)n+=std::countl_one(a[b-1]);}
    }
    return n;
  }
  Row ends(int dir)const{
    Row r;
    for(int i=0;i<3;++i){
      M before=dir>0?(a[i]<<1)|(i?a[i-1]>>63:0):(a[i]>>1)|(i<2?a[i+1]<<63:0);
      r.a[i]=a[i]&~before;
    }
    return r;
  }
};
struct Tile {int k,x,y,w,h;};
struct Corner {int x=0,y=0,dx=0,dy=0,n=1000;M orient[2]{};};
struct Search {
  int side,first,order;
  std::uint64_t budget,nodes=0,lineCuts=0,cornerCuts=0,mandatoryCuts=0;
  bool partial=false,found=false;
  std::array<Row,cap> rows{},cols{};
  std::array<int,cap+1> edgeX{},edgeY{};
  std::vector<Tile> fixed,proof;
  Search(int s,int first,int order,std::uint64_t limit):side(s),first(first),order(order),budget(limit){
    for(int i=0;i<s;++i){rows[i].toggle(0,s);cols[i].toggle(0,s);}
    edgeX[0]=edgeX[s]=edgeY[0]=edgeY[s]=1;
  }
  void place(Tile t,int sign){
    for(int y=t.y;y<t.y+t.h;++y)rows[y].toggle(t.x,t.x+t.w);
    for(int x=t.x;x<t.x+t.w;++x)cols[x].toggle(t.y,t.y+t.h);
    edgeX[t.x]+=sign;edgeX[t.x+t.w]+=sign;edgeY[t.y]+=sign;edgeY[t.y+t.h]+=sign;
  }
  static M upto(int k){return k>=51?((M{1}<<51)-1):((M{1}<<k)-1);}
  static std::bitset<cap+1> lengths(M labels){
    std::bitset<cap+1> out(1);
    for(M v=labels;v;v&=v-1){int k=std::countr_zero(v)+1;out|=(out<<k)|(out<<(k+1));}
    return out;
  }
  static bool lineOK(const Row& row,const std::bitset<cap+1>& spans){
    const Row starts=row.ends(1);
    for(int i=0;i<3;++i)for(M b=starts.a[i];b;b&=b-1){
      int x=64*i+std::countr_zero(b);if(!spans[row.extent(x,1)])return false;
    }
    return true;
  }
  bool mandatory(M labels,const std::bitset<cap+1>& sums,const std::vector<int>& yc,const std::vector<int>& xc) const {
    struct Band { int l,r,low,high; bool horizontal; };
    std::vector<Band> bands;
    std::vector<int> sizes;
    std::array<bool,cap+1> seen{};
    auto collect=[&](const auto& cuts,const auto& source,bool horizontal){
      for(std::size_t i=0;i+1<cuts.size();++i){
        const Row& row=source[cuts[i]];const Row starts=row.ends(1);
        for(int word=0;word<3;++word)for(M v=starts.a[word];v;v&=v-1){
          int l=word*64+std::countr_zero(v),length=row.extent(l,1);
          bands.push_back({l,l+length,cuts[i],cuts[i+1],horizontal});
          if(!seen[length]){sizes.push_back(length);seen[length]=true;}
        }
      }
    };
    collect(yc,rows,true);collect(xc,cols,false);
    struct Mandatory {M need=0,shortOK=0,longOK=0;};
    std::array<Mandatory,cap+1> bySize{};
    M any=0;
    for(M v=labels;v;v&=v-1){
      M bit=v&-v;int k=std::countr_zero(v)+1;
      auto without=lengths(labels^bit);
      auto lost=sums&~without;if(lost.none())continue;
      for(int d:sizes)if(lost[d]){
        auto& f=bySize[d];f.need|=bit;any|=bit;
        if(d>=k&&without[d-k])f.shortOK|=bit;
        if(d>=k+1&&without[d-k-1])f.longOK|=bit;
      }
    }
    if(!any)return true;
    struct Box{int l,r,d,t;};
    std::array<std::array<Box,2>,52> boxes{};
    for(M v=any;v;v&=v-1){int k=std::countr_zero(v)+1;for(int j=0;j<2;++j)boxes[k][j]={0,side-k-j,0,side-k-1+j};}
    for(const auto& b:bands){
      const auto& f=bySize[b.r-b.l];
      for(M m=f.need;m;m&=m-1){
        const M bit=m&-m;int k=std::countr_zero(m)+1;
        bool possible=false;
        for(int j=0;j<2;++j){
          auto& p=boxes[k][j];int w=k+j,h=k+1-j;
          if(!((b.horizontal?j:1-j)?f.longOK&bit:f.shortOK&bit)){p.r=-1;continue;}
          if(b.horizontal){
            p.l=std::max(p.l,b.l);p.r=std::min(p.r,b.r-w);
            p.d=std::max(p.d,b.high-h);p.t=std::min(p.t,b.low);
          }else{
            p.l=std::max(p.l,b.high-w);p.r=std::min(p.r,b.low);
            p.d=std::max(p.d,b.l);p.t=std::min(p.t,b.r-h);
          }
          possible|=(p.l<=p.r&&p.d<=p.t);
        }
        if(!possible)return false;
      }
    }
    struct Envelope{int minRight,maxLeft,minTop,maxBottom;};
    std::vector<Envelope> envelopes;
    for(M v=any;v;v&=v-1){
      const int k=std::countr_zero(v)+1;Envelope e{side+1,-1,side+1,-1};
      for(int j=0;j<2;++j){
        const int w=k+j,h=k+1-j;
        Box p=boxes[k][j];if(p.l>p.r || p.d>p.t)continue;
        for(int y=p.d;y<=p.t;){
          Row common=rows[y];
          auto start=std::upper_bound(yc.begin(),yc.end(),y);
          for(auto it=start;it!=yc.end()&&*it<y+h;++it)for(int z=0;z<3;++z)common.a[z]&=rows[*it].a[z];
          // Shape stays constant while neither the bottom nor top crosses a band boundary.
          int next=std::min(p.t+1,*start);
          auto high=std::lower_bound(yc.begin(),yc.end(),y+h);
          if(high!=yc.end())next=std::min(next,*high-h+1);
          const Row gaps=common.ends(1);
          for(int z=0;z<3;++z)for(M m=gaps.a[z];m;m&=m-1){
            int x=64*z+std::countr_zero(m),run=common.extent(x,1);
            int l=std::max(x,p.l),r=std::min(x+run-w,p.r);if(l>r)continue;
            e.minRight=std::min(e.minRight,l+w);e.maxLeft=std::max(e.maxLeft,r);
            e.minTop=std::min(e.minTop,y+h);e.maxBottom=std::max(e.maxBottom,next-1);
          }
          y=next;
        }
      }
      if(e.maxLeft<0)return false;
      for(const auto& a:envelopes)if(a.minRight>e.maxLeft && e.minRight>a.maxLeft &&
        a.minTop>e.maxBottom && e.minTop>a.maxBottom)return false;
      envelopes.push_back(e);
    }
    return true;
  }
  Corner choose(M labels,const std::vector<int>& ycuts)const{
    const int maxk=std::bit_width(labels);
    Corner best{};
    for(std::size_t i=0;i+1<ycuts.size();++i)for(int dir=0;dir<2;++dir){
      const int dy=dir?1:-1,y=dir?ycuts[i]:ycuts[i+1]-1,prev=y-dy;
      const Row& row=rows[y];
      const bool outside=prev<0||prev>=side;
      for(int xi=0;xi<2;++xi){
        const int dx=(xi ^ (order&1))?1:-1;
        Row hc=row.ends(dx);
        for(int word=0;word<3;++word)for(M v=hc.a[word] & (outside?~M{0}:~rows[prev].a[word]);v;v&=v-1){
          const int x=word*64+std::countr_zero(v);
          int al=0,bl=0;
          int tight=side;
          for(int j=static_cast<int>(i);j>=0 && j+1<static_cast<int>(ycuts.size());j+=dy){
            const int y0=ycuts[j],y1=ycuts[j+1];
            const int depth=dy>0?y1-y:y-y0+1;
            tight=std::min(tight,rows[y0].extent(x,dx));
            if(!tight)break;
            al=std::max(al,std::min(tight,depth-1));
            bl=std::max(bl,std::min(tight-1,depth));
            if(depth>=maxk+1)break;
          }
          int bound=maxk;
          const bool outer=(x==0||x==side-1)&&(y==0||y==side-1);
          if(outer)bound=std::min(bound,first);
          M os[2]={labels&upto(std::min(al,bound)),labels&upto(std::min(bl,bound))};
          const int available=std::popcount(os[0])+std::popcount(os[1]);
          if(available<best.n){best={x,y,dx,dy,available,{os[0],os[1]}};if(!available)return best;}
        }
      }
    }
    return best;
  }
  void dfs(M left){
    if(partial||found)return;
    if(nodes>=budget){partial=true;return;}++nodes;
    if(!left){found=true;proof=fixed;return;}
    const auto lens=lengths(left);
    std::vector<int> ycuts,xcuts;
    for(int i=0;i<side;++i){
      if(edgeX[i])xcuts.push_back(i);
      if(edgeX[i]&&!lineOK(cols[i],lens)){++lineCuts;return;}
      if(edgeY[i]){
        if(!lineOK(rows[i],lens)){++lineCuts;return;}
        ycuts.push_back(i);
      }
    }
    ycuts.push_back(side);xcuts.push_back(side);
    if(!mandatory(left,lens,ycuts,xcuts)){++mandatoryCuts;return;}
    const Corner c=choose(left,ycuts);
    if(!c.n||c.n==1000){++cornerCuts;return;}
    M options=c.orient[0]|c.orient[1];
    while(options){
      const int k=(order&2)?std::countr_zero(options)+1:std::bit_width(options);
      M bit=M{1}<<(k-1);options^=bit;
      for(int o=0;o<2;++o){
        int j=(order&4)?1-o:o;if(!(c.orient[j]&bit))continue;
        const int w=k+j,h=k+1-j;
        const int x=c.dx>0?c.x:c.x-w+1,y=c.dy>0?c.y:c.y-h+1;
        if((x==0||x+w==side)&&(y==0||y+h==side)&&k>first)continue;
        Tile t{k,x,y,w,h};place(t,1);fixed.push_back(t);dfs(left^bit);fixed.pop_back();place(t,-1);
        if(found||partial)return;
      }
    }
  }
};
#include <cmath>
#include <unordered_set>
std::unordered_set<M> failed;
struct SmallSquareSearch {
 M whole;int upper;std::uint64_t limit;
 std::array<int,cap*cap+1> roots{};
 std::array<std::uint64_t,13> count{},squareArea{},fit{},line{},solved{},partial{};
 std::uint64_t visits=0,tested=0;
 SmallSquareSearch(M m,int bound,std::uint64_t nodeCap):whole(m),upper(bound),limit(nodeCap){
   for(int n=2;n<=cap;n+=2)roots[n*n]=n;
 }
 void run(M remaining,int size,M mask,int area,int maximum){
   if(size){
     ++count[size];int side=roots[area];if(side && (size<=std::popcount(whole)/4 || side==32||side==96||side==144||side==112)){
       ++squareArea[size];
       // If side=max+1 its tile occupies side x (side-1). The remaining
       // one-cell strip accepts only label 1 and needs the entire side.
       if(side>maximum+1){
         ++fit[size];if(!failed.contains(mask)){bool witness=false;auto spans=Search::lengths(mask);
         if(spans[side]){
           ++line[size];bool incomplete=false;
           for(M v=mask;v;v&=v-1){
             int k=std::countr_zero(v)+1;M bit=v&-v;
             auto rest=Search::lengths(mask^bit);
             if(!rest[side-k]||!rest[side-k-1])continue;
             Search s(side,k,0,limit);Tile t{k,0,0,k+1,k};s.place(t,1);s.fixed.push_back(t);
             s.dfs(mask^bit);visits+=s.nodes;++tested;
             if(s.found){witness=true;++solved[size];std::cout<<"witness "<<std::hex<<mask<<std::dec<<" "<<side;
               for(auto q:s.proof)std::cout<<" "<<q.k<<","<<q.x<<","<<q.y<<","<<q.w<<","<<q.h;
               std::cout<<"\n";incomplete=false;break;}
             if(s.partial){incomplete=true;std::cout<<"partial "<<std::hex<<mask<<std::dec<<" "<<k<<" "<<side<<"\n";}
           }
           if(incomplete)++partial[size];if(!incomplete&&!witness)failed.insert(mask);
         }else failed.insert(mask);}
       }
     }
   }
   if(size==upper)return;
   while(remaining){M bit=remaining&-remaining;int k=std::countr_zero(remaining)+1;remaining^=bit;
     run(remaining,size+1,mask|bit,area+k*(k+1),k);
   }
 }
};
int main(){M mask;while(std::cin>>std::hex>>mask){int n=std::popcount(mask),bound=n/3;if(bound>12)return 2;
 SmallSquareSearch s(mask,bound,1000000);s.run(mask,0,0,0,0);
 std::cout<<"case "<<std::hex<<mask<<std::dec<<" "<<failed.size()<<" "<<s.tested<<" "<<s.visits<<"\n";
 for(int k=1;k<=bound;++k)std::cout<<"class "<<k<<" "<<s.count[k]<<" "<<s.squareArea[k]<<" "<<s.fit[k]<<" "<<s.line[k]<<" "<<s.solved[k]<<" "<<s.partial[k]<<"\n";
 std::cout<<std::flush;}}