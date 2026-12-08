// Deliberately collide every fingerprint; recover the known abstract cycle using exact rational endpoints alone.
#include "pyth_product_graph.hpp"
int main(int argc,char**argv){
    if(argc!=2)return 2;
    const bool positive=std::stoi(argv[1])!=0;
    std::vector<Direction> d={{8,1,0,0},{2,1,0,0},{12,1,0,0},{4,3,0,0},{18,1,0,0},{9,2,0,0},{27,1,0,0},{3,1,0,0}};
    std::vector<End> ends;
    for(unsigned i=0;i<(positive?8:6);i+=2){
        u64 base=(u64(i)<<33)|(u64(i+1)<<1);
        ends.push_back({0,base});ends.push_back({0,base|1});
    }
    Stats stats;bool cycle=analyse(ends,d,stats);
    if(cycle!=positive||stats.hash_collisions!=1)return 3;
    std::cout<<"control "<<positive<<" passed\n";
}
