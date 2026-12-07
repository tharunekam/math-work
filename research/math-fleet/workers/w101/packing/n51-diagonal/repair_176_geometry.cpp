#define main packing_cli_main
#include "four_direction_packing.cpp"
#undef main
struct Repair{
 int geom,r,order;M small,target;std::uint64_t budget,trials=0,nodes=0,exhausted=0,partial=0;
 bool found=false;
 std::vector<Tile> retained;std::vector<M> open;
 void branch(int i,int left,M release){
   if(found)return;
   if(left){
     for(int j=i;j+left<=static_cast<int>(retained.size());++j){
       branch(j+1,left-1,release|(M{1}<<(retained[j].k-1)));if(found)return;
     }
     return;
   }
   ++trials;Search search(176,51,order,budget);M remaining=target;
   for(auto t:retained){M bit=M{1}<<(t.k-1);if(release&bit)continue;
     search.place(t,1);search.fixed.push_back(t);remaining^=bit;
   }
   search.dfs(remaining);nodes+=search.nodes;
   if(search.found){
     found=true;std::cout<<"witness "<<geom<<" "<<std::hex<<small<<" "<<release<<std::dec;
     for(auto t:search.proof)std::cout<<" "<<t.k<<","<<t.x<<","<<t.y<<","<<t.w<<","<<t.h;
     std::cout<<"\n";
   }else if(search.partial){++partial;open.push_back(release);}
   else ++exhausted;
 }
};
int main(int argc,char**argv){
 if(argc!=4 && argc!=5)return 2;
 const bool selected=argc==5 && std::string(argv[4])=="selected";
 if(argc==5 && !selected)return 2;
 int r=std::stoi(argv[1]),order=std::stoi(argv[3]);auto budget=std::stoull(argv[2]);
 int id,n;M small;
 while(std::cin>>id>>std::hex>>small>>std::dec>>n){
   M target=((M{1}<<51)-1)^small;Repair q{};q.geom=id;q.r=r;q.order=order;q.small=small;q.target=target;q.budget=budget;
   for(int i=0;i<n;++i){Tile t;std::cin>>t.k>>t.x>>t.y>>t.w>>t.h;
     if(target&(M{1}<<(t.k-1)))q.retained.push_back(t);
   }
   if(selected){
     M release; if(!(std::cin>>std::hex>>release>>std::dec))return 2;
     M allowed=0;for(auto t:q.retained)allowed|=M{1}<<(t.k-1);
     if((release & ~allowed) || std::popcount(release)!=r)return 2;
     q.branch(0,0,release);
   }else q.branch(0,r,0);
   std::cout<<"result "<<id<<" "<<std::hex<<small<<std::dec<<" "<<r<<" "<<q.retained.size()<<" "<<q.trials<<" "<<q.nodes<<" "<<q.exhausted<<" "<<q.partial;
   for(M m:q.open)std::cout<<" "<<std::hex<<m<<std::dec;
   std::cout<<"\n";
 }
}
