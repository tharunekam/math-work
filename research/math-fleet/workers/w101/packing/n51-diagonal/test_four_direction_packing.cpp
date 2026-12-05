#define main packing_cli_main
#include "four_direction_packing.cpp"
#undef main
#include <random>
int main(){
 std::mt19937 gen(314229);std::uint64_t tested=0;
 for(int n=0;n<1000;++n){
   Row row;std::array<bool,cap> cells{};
   for(int j=0;j<15;++j){int l=gen()%cap,r=gen()%cap;if(l>r)std::swap(l,r);++r;
     row.toggle(l,r);for(int x=l;x<r;++x)cells[x]=!cells[x];}
   for(int dir:{-1,1})for(int x=0;x<cap;++x){
     int length=0;for(int j=x;j>=0&&j<cap&&cells[j];j+=dir)++length;
     if(length!=row.extent(x,dir))return 2;
     int before=x-dir;bool end=cells[x]&&(before<0||before>=cap||!cells[before]);
     if(end!=row.ends(dir).bit(x))return 3;
     ++tested;
   }
 }
 std::cout<<"bit-extents-and-ends="<<tested<<"\n";
 int s,k,n;
 while(std::cin>>s>>k>>n){
   std::vector<Tile> all;M full=0;
   for(int i=0;i<n;++i){Tile t;std::cin>>t.k>>t.x>>t.y>>t.w>>t.h;all.push_back(t);full|=M{1}<<(t.k-1);}
   for(int order=0;order<8;++order){
     Search search(s,k,order,1);auto left=full;
     Tile first{k,0,0,k+1,k};search.place(first,1);left^=M{1}<<(k-1);int cnt=1;
     while(left){
       auto lens=Search::lengths(left);std::vector<int> yc;
       for(int x=0;x<s;++x){
         if(!Search::lineOK(search.cols[x],lens)||!Search::lineOK(search.rows[x],lens))return 4;
         if(search.edgeY[x])yc.push_back(x);
       }
       yc.push_back(s);std::vector<int> xc;for(int v=0;v<=s;++v)if(search.edgeX[v])xc.push_back(v);
       if(!search.mandatory(left,lens,yc,xc))return 8;
       Corner c=search.choose(left,yc);bool found=false;
       for(auto t:all)if(left&(M{1}<<(t.k-1))){
         if(!(t.x<=c.x&&c.x<t.x+t.w&&t.y<=c.y&&c.y<t.y+t.h))continue;
         int o=t.w-t.k;int px=c.dx>0?c.x:c.x-t.w+1,py=c.dy>0?c.y:c.y-t.h+1;
         if(t.x!=px||t.y!=py||!(c.orient[o]&(M{1}<<(t.k-1))))return 5;
         search.place(t,1);left^=M{1}<<(t.k-1);++cnt;found=true;break;
       }
       if(!found)return 6;
     }
     for(int y=0;y<s;++y)if(search.rows[y].a!=std::array<M,3>{})return 7;
     std::cout<<"replay "<<s<<" "<<std::hex<<full<<std::dec<<" "<<k<<" "<<order<<" "<<cnt<<"\n";
   }
 }
}
