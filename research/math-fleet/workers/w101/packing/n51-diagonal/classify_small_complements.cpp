#define main packing_cli_main
#include "four_direction_packing.cpp"
#undef main
#include <cmath>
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
     ++count[size];int side=roots[area];if(side){
       ++squareArea[size];
       // If side=max+1 its tile occupies side x (side-1). The remaining
       // one-cell strip accepts only label 1 and needs the entire side.
       if(side>maximum+1){
         ++fit[size];auto spans=Search::lengths(mask);
         if(spans[side]){
           ++line[size];bool incomplete=false;
           for(M v=mask;v;v&=v-1){
             int k=std::countr_zero(v)+1;M bit=v&-v;
             auto rest=Search::lengths(mask^bit);
             if(!rest[side-k]||!rest[side-k-1])continue;
             Search s(side,k,0,limit);Tile t{k,0,0,k+1,k};s.place(t,1);s.fixed.push_back(t);
             s.dfs(mask^bit);visits+=s.nodes;++tested;
             if(s.found){++solved[size];std::cout<<"witness "<<std::hex<<mask<<std::dec<<" "<<side;
               for(auto q:s.proof)std::cout<<" "<<q.k<<","<<q.x<<","<<q.y<<","<<q.w<<","<<q.h;
               std::cout<<"\n";incomplete=false;break;}
             if(s.partial){incomplete=true;std::cout<<"partial "<<std::hex<<mask<<std::dec<<" "<<k<<" "<<side<<"\n";}
           }
           if(incomplete)++partial[size];
         }
       }
     }
   }
   if(size==upper)return;
   while(remaining){M bit=remaining&-remaining;int k=std::countr_zero(remaining)+1;remaining^=bit;
     run(remaining,size+1,mask|bit,area+k*(k+1),k);
   }
 }
};
int main(int argc,char**argv){
 if(argc!=4)return 2;
 M mask=std::stoull(argv[1],nullptr,16);int bound=std::stoi(argv[2]);if(bound>12)return 2;
 SmallSquareSearch s(mask,bound,std::stoull(argv[3]));s.run(mask,0,0,0,0);
 std::cout<<"tested="<<s.tested<<"\nvisits="<<s.visits<<"\n";
 for(int k=1;k<=bound;++k)std::cout<<"class "<<k<<" "<<s.count[k]<<" "<<s.squareArea[k]<<" "<<s.fit[k]<<" "<<s.line[k]<<" "<<s.solved[k]<<" "<<s.partial[k]<<"\n";
}
