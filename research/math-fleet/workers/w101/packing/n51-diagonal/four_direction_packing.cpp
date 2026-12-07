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
  std::uint64_t budget,nodes=0,lineCuts=0,cornerCuts=0,mandatoryCuts=0,capacityCuts=0,jointCuts=0;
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
  bool jointScanPossible(M labels,const std::vector<int>& yc,const std::vector<int>& xc) const {
    struct Line {bool horizontal;int low,high,length;std::vector<int> gaps;};
    std::vector<Line> lines;
    std::bitset<2*cap+1> sums(1);
    for(M v=labels;v;v&=v-1){int k=std::countr_zero(v)+1;sums|=(sums<<k)|(sums<<(k+1));}
    auto gather=[&](bool hor,const auto& cuts,const auto& shape){
      for(std::size_t n=0;n+1<cuts.size();++n){
        const int pos=cuts[n];const Row& row=shape[pos];Row starts=row.ends(1);
        Line current{hor,pos,cuts[n+1],0,{}};
        for(int z=0;z<3;++z)for(M v=starts.a[z];v;v&=v-1){
          int x=z*64+std::countr_zero(v),len=row.extent(x,1);
          current.length+=len;current.gaps.push_back(len);
        }
        if(current.length>0){
          if(!sums[current.length])return false;
          lines.push_back(std::move(current));
        }
      }
      return true;
    };
    if(!gather(true,yc,rows)||!gather(false,xc,cols))return false;
    std::array<std::bitset<cap+1>,43> known{},has{};
    auto pairOK=[&](int aa,int bb){
      int a=std::min(aa,bb),b=std::max(aa,bb);
      if(!sums[a+b])return false;
      if(a>42)return true;
      if(known[a][b])return bool(has[a][b]);
      int visits=0;
      auto subset=[&](auto&& recur,M chosen,M avail,int value,int count)->bool{
        if(++visits>160)return true;
        if(value+count>=a && lengths(labels^chosen)[b])return true;
        while(avail){
          int k=std::countr_zero(avail)+1;M bit=avail&-avail;
          if(value+k>a)break;
          avail^=bit;if(recur(recur,chosen|bit,avail,value+k,count+1))return true;
        }
        return false;
      };
      bool ok=subset(subset,0,labels,0,0);
      known[a].set(b);has[a][b]=ok;return ok;
    };
    const int maxWidth=std::bit_width(labels)+1;
    for(std::size_t i=0;i<lines.size();++i){
      const auto& a=lines[i];
      for(std::size_t u=0;u<a.gaps.size();++u)for(std::size_t v=0;v<u;++v)
        if(!pairOK(a.gaps[u],a.gaps[v]))return false;
      for(std::size_t j=0;j<i;++j){
        const auto& b=lines[j];bool distinct;
        if(a.horizontal==b.horizontal)distinct=std::max(a.high-1-b.low,b.high-1-a.low)>=maxWidth;
        else {int x=a.horizontal?b.low:a.low,y=a.horizontal?a.low:b.low;distinct=!rows[y].bit(x);}
        if(!distinct)continue;
        if(!pairOK(a.length,b.length))return false;
        if(a.gaps.size()>1||b.gaps.size()>1)for(int l:a.gaps)for(int k:b.gaps)if(!pairOK(l,k))return false;
      }
    }
    return true;
  }
  bool cellCapacity(M labels,const std::vector<int>& yc,const std::vector<int>& xc) const {
    const int nx=static_cast<int>(xc.size())-1,ny=static_cast<int>(yc.size())-1;
    std::array<int,cap+1> xindex{};for(int i=0;i<=nx;++i)xindex[xc[i]]=i;
    const int largest=std::bit_width(labels),smallest=std::countr_zero(labels)+1;
    struct Box{int l,r,b,t,cap;};
    std::vector<Box> boxes;
    bool fits=false;
    for(int b=0;b<ny;++b){
      Row common=rows[yc[b]];
      for(int t=b;t<ny;++t){
        if(t>b)for(int z=0;z<3;++z)common.a[z]&=rows[yc[t]].a[z];
        if(!(common.a[0]|common.a[1]|common.a[2]))break;
        int h=yc[t+1]-yc[b];if(h<smallest)continue;
        Row starts=common.ends(1);
        for(int z=0;z<3;++z)for(M bits=starts.a[z];bits;bits&=bits-1){
          int x=64*z+std::countr_zero(bits),w=common.extent(x,1);
          int capacity=std::min(largest,std::min(w,h)-(w==h));
          if(capacity<smallest)continue;
          fits|=capacity==largest;
          boxes.push_back({xindex[x],xindex[x+w],b,t+1,capacity});
        }
      }
    }
    if(!fits)return false;
    // Every cell of a fitting empty box admits a placement of its maximal oblong
    // by sliding along both coordinates. Descending capacities charge each cell once.
    std::sort(boxes.begin(),boxes.end(),[](const Box& a,const Box& b){return a.cap>b.cap;});
    std::vector<Row> covered(ny);
    std::array<int,52> capacities{};
    int totalCovered=0;
    for(const auto& box:boxes){
      for(int y=box.b;y<box.t;++y){
        Row& slice=covered[y];
        for(int x=box.l;x<box.r;++x)if(!slice.bit(x)){
          slice.a[x/64]|=M{1}<<(x%64);
          int a=(xc[x+1]-xc[x])*(yc[y+1]-yc[y]);
          capacities[box.cap]+=a;totalCovered+=a;
        }
      }
    }
    int full=0,available=0,demand=0;
    for(int k=1;k<=largest;++k){if(labels&(M{1}<<(k-1)))full+=k*(k+1);}
    if(totalCovered!=full)return false;
    for(int k=1;k<=largest;++k) {
      if(labels&(M{1}<<(k-1)))available+=k*(k+1);
      demand+=capacities[k];if(demand>available)return false;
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
    if(!cellCapacity(left,ycuts,xcuts)){++capacityCuts;return;}
    if(!jointScanPossible(left,ycuts,xcuts)){++jointCuts;return;}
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
int main(int argc,char**argv){
 if(argc!=6)return 2;
 int side=std::stoi(argv[1]),k=std::stoi(argv[3]),ord=std::stoi(argv[5]);M mask=std::stoull(argv[2],nullptr,16);
 if(side<1||side>cap||k<1||k>=side||!(mask&(M{1}<<(k-1)))||(mask>>51))return 2;
 int area=0;for(M v=mask;v;v&=v-1){int j=std::countr_zero(v)+1;area+=j*(j+1);}
 if(area!=side*side)return 2;
 Search s(side,k,ord,std::stoull(argv[4]));Tile first{k,0,0,k+1,k};s.place(first,1);s.fixed.push_back(first);s.dfs(mask^(M{1}<<(k-1)));
 std::cout<<"status="<<(s.found?"witness":s.partial?"partial":"exhausted")<<"\nnodes="<<s.nodes<<"\nline_cuts="<<s.lineCuts<<"\nmandatory_cuts="<<s.mandatoryCuts<<"\ncapacity_cuts="<<s.capacityCuts<<"\njoint_cuts="<<s.jointCuts<<"\ncorner_cuts="<<s.cornerCuts<<"\n";
 if(s.found)for(auto t:s.proof)std::cout<<"tile "<<t.k<<" "<<t.x<<" "<<t.y<<" "<<t.w<<" "<<t.h<<"\n";
 return 0;
}
