#include <algorithm>
#include <array>
#include <bit>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <unordered_set>
#include <vector>
using M=std::uint64_t;using R=__uint128_t;
struct T{int k,x,y,w,h;};
struct Corner{int x=0,y=0,dx=0,dy=0;M opts[2]{};int count=1000;};
struct Driver{
 int id,count,maxArea,maxDim;std::uint64_t budget,patches=0,visits=0,limited=0,created=0;
 std::vector<T> tiles,made;std::vector<M> adjacent;M source=0,mask=0;
 std::array<R,126> rows{};int W,H,X,Y;
 std::unordered_set<M> seenPatches;
 std::unordered_set<M>& prior;std::uint64_t n=0,candidates=0;bool stopped=false,success=false;
 Driver(int id,int c,int a,int d,std::uint64_t b,std::unordered_set<M>& registered)
    :id(id),count(c),maxArea(a),maxDim(d),budget(b),prior(registered){}
 static M bit(int k){return M{1}<<(k-1);}
 static int low(R v){return static_cast<M>(v)?std::countr_zero(static_cast<M>(v)):64+std::countr_zero(static_cast<M>(v>>64));}
 static int extent(R v,int x,int dx){return dx>0?std::countr_one(static_cast<M>(v>>x)):std::countl_one(static_cast<M>((v<<(127-x))>>64));}
 static M up(int k){return (M{1}<<std::min(51,k))-1;}
 static bool touches(const T&a,const T&b){
   bool vert=(a.x+a.w==b.x||b.x+b.w==a.x)&&std::max(a.y,b.y)<std::min(a.y+a.h,b.y+b.h);
   bool hor=(a.y+a.h==b.y||b.y+b.h==a.y)&&std::max(a.x,b.x)<std::min(a.x+a.w,b.x+b.w);
   return vert||hor;
 }
 Corner choose(M labels)const{
   Corner best;
   for(int y=0;y<H;++y){
     const R row=rows[y];if(!row)continue;
     for(int dx:{1,-1})for(int dy:{1,-1}){
       R hor=row&~(dx>0?row<<1:row>>1);
       int prev=y-dy;R vert=row&~(prev>=0&&prev<H?rows[prev]:0);
       for(R v=hor&vert;v;v&=v-1){
         int x=low(v),tight=std::min(W,52),a=0,b=0,h=1;
         for(int s=y;s>=0&&s<H&&h<=52;s+=dy,h++){
           tight=std::min(tight,extent(rows[s],x,dx));if(!tight)break;
           a=std::max(a,std::min(tight,h-1));b=std::max(b,std::min(tight-1,h));
         }
         M u=labels&up(a),w=labels&up(b);int options=std::popcount(u)+std::popcount(w);
         if(options<best.count){best={x,y,dx,dy,{u,w},options};if(!options)return best;}
       }
     }
   }
   return best;
 }
 void tile(M left,M used,int area){
   if(n>=budget){stopped=true;return;}++n;
   if(!area){
     if(left)return;success=true;
     M final=used|(source&~mask);if(final==source||!prior.insert(final).second)return;
     ++created;std::cout<<"square "<<id<<" "<<std::hex<<final<<" "<<mask<<std::dec;
     for(auto t:made)std::cout<<" "<<t.k<<","<<X+t.x<<","<<Y+t.y<<","<<t.w<<","<<t.h;
     std::cout<<"\n";
     return;
   }
   int hi=static_cast<int>(std::sqrt(area));while(hi*(hi+1)>area)--hi;
   left&=up(hi);if(!left)return;
   M spans=1;for(M v=left;v;v&=v-1){int k=std::countr_zero(v)+1;spans|=(spans<<k)|(spans<<(k+1));}
   R prev=~R{0};
   for(int y=0;y<H;++y)if(rows[y]!=prev){
     prev=rows[y];for(R v=prev&~(prev<<1);v;v&=v-1){int w=extent(prev,low(v),1);if(w<64&&!(spans&(M{1}<<w)))return;}
   }
   auto c=choose(left);if(!c.count||c.count==1000)return;
   M options=c.opts[0]|c.opts[1];
   while(options){
     int k=std::bit_width(options);M b=bit(k);options^=b;
     for(int j=0;j<2;++j)if(c.opts[j]&b){
       int w=k+j,h=k+1-j,x=c.dx>0?c.x:c.x-w+1,y=c.dy>0?c.y:c.y-h+1;
       R portion=((R{1}<<w)-1)<<x;
       for(int t=y;t<y+h;++t)rows[t]^=portion;
       made.push_back({k,x,y,w,h});tile(left^b,used|b,area-k*(k+1));made.pop_back();
       for(int t=y;t<y+h;++t)rows[t]^=portion;
       if(stopped||success)return;
     }
   }
 }
 void inventories(M labels,int area,M chosen,int totalArea){
   if(area==0){
     const M final=(source&~mask)|chosen;
     if(prior.count(final)||final==source)return;
     int big=std::bit_width(chosen);bool fit=false;
     for(int o=0;o<2 && !fit;++o){
       int w=big+o,h=big+1-o;
       for(int y=0;y+h<=H && !fit;++y){R common=~R{0};for(int yy=y;yy<y+h;++yy)common&=rows[yy];
         for(R starts=common&~(common<<1);starts;starts&=starts-1)
          if(extent(common,low(starts),1)>=w){fit=true;break;}}
     }
     if(!fit)return;
     n=0;stopped=false;success=false;++candidates;
     tile(chosen,0,totalArea); visits+=n;limited+=stopped;return;
   }
   if(!labels||area<=0)return;
   int highest=std::bit_width(labels);M bitv=bit(highest);labels^=bitv;
   if(highest*(highest+1)<=area)inventories(labels,area-highest*(highest+1),chosen|bitv,totalArea);
   inventories(labels,area,chosen,totalArea);
 }
 void patchesFrom(M removed,M fringe,int size){
   if(!seenPatches.insert(removed).second)return;
   int x0=176,y0=176,x1=0,y1=0,area=0;M lab=0;
   for(M v=removed;v;v&=v-1){auto t=tiles[std::countr_zero(v)];x0=std::min(x0,t.x);y0=std::min(y0,t.y);
     x1=std::max(x1,t.x+t.w);y1=std::max(y1,t.y+t.h);area+=t.w*t.h;lab|=bit(t.k);}
   if(area>maxArea||x1-x0>maxDim||y1-y0>maxDim)return;
   if(size==count){
     
     X=x0;Y=y0;W=x1-x0;H=y1-y0;mask=lab;std::fill_n(rows.begin(),H,R{0});
     for(M v=removed;v;v&=v-1){auto t=tiles[std::countr_zero(v)];R p=((R{1}<<t.w)-1)<<(t.x-X);
       for(int y=t.y-Y;y<t.y-Y+t.h;++y)rows[y]|=p;}
     M allowed=up(std::min(W,H))&~(source^lab);int largest=std::sqrt(area);while(largest*(largest+1)>area)--largest;
     inventories(allowed&up(largest),area,0,area);++patches;
     return;
   }
   for(M v=fringe&~removed;v;v&=v-1){int i=std::countr_zero(v);M b=M{1}<<i;patchesFrom(removed|b,fringe|adjacent[i],size+1);}
 }
 void run(){
   adjacent.resize(tiles.size());
   for(std::size_t i=0;i<tiles.size();++i){source|=bit(tiles[i].k);
     for(std::size_t j=0;j<tiles.size();++j)if(touches(tiles[i],tiles[j]))adjacent[i]|=M{1}<<j;}
   for(std::size_t i=0;i<tiles.size();++i)patchesFrom(M{1}<<i,adjacent[i],1);
   std::cout<<"result "<<id<<" "<<patches<<" "<<visits<<" "<<limited<<" "<<created<<" "<<candidates<<"\n";
 }
};
int main(int argc,char**argv){if(argc!=5)return 2;int id,n;std::unordered_set<M> prior;
 while(std::cin>>id>>n){Driver d(id,std::stoi(argv[1]),std::stoi(argv[2]),std::stoi(argv[3]),std::stoull(argv[4]),prior);
   for(int i=0;i<n;++i){T t;std::cin>>t.k>>t.x>>t.y>>t.w>>t.h;d.tiles.push_back(t);}d.run();}
}
