// Enumerate homothetic domino squares whose paired-oblong lift has high minimum.
// Usage: ./interval LOW HIGH MAX_NODES SHARD SHARDS
// A reduced k by 2k domino at scale t expands to oblongs 2tk-1 and 2tk.
#define main original_domino_prefix_driver
#include "classify_scaled_domino_squares.cpp"
#undef main

int main(int argc,char**argv) {
 if(argc!=6)return 2;
 const int low=std::stoi(argv[1]), high=std::stoi(argv[2]);
 const long long budget=std::stoll(argv[3]);
 const int shard=std::stoi(argv[4]), shards=std::stoi(argv[5]);
 if(low<1||high<low||high-low>24||high>=63||budget<1||shards<=0||shard<0||shard>=shards)return 2;
 const Mask end=Mask{1}<<(high-low+1);
 int total=0;for(int k=low;k<=high;++k)total+=2*k*k;
 vector<int> root(total+1);
 for(int s=2;s*s<=total;s+=2)root[s*s]=s;
 std::uint64_t area_cases=0,own_balance=0,visits=0,partial=0,positives=0;
 int area=0;
 for(Mask t=1;t<end;++t) {
   const Mask g=t^(t>>1), flip=t&-t;
   const int k=low+std::countr_zero(flip);
   area+=((g&flip)?2:-2)*k*k;
   if(t%shards!=static_cast<Mask>(shard))continue;
   const int side=root[area];
   if(!side)continue;
   const int largest=low+63-std::countl_zero(g);
   if(2*largest>side)continue;
   ++area_cases;
   std::bitset<2048> sums(1);int odd_total=0;
   vector<int> labels;
   for(Mask v=g;v;v&=v-1){int x=low+std::countr_zero(v);labels.push_back(x);if(x%2){sums|=sums<<x;odd_total+=x;}}
   if(odd_total%2 || !sums[odd_total/2])continue;
   ++own_balance;
   Solver box{};box.side=side;box.limit=budget;box.n=static_cast<int>(labels.size());box.rotate=true;
   for(int j:labels){box.width.push_back(j);box.height.push_back(2*j);}
   const bool found=box.run();visits+=box.visits;
   const Mask full=g<<(low-1);
   if(box.reached_limit){++partial;std::cout<<"partial "<<side<<" "<<std::hex<<full<<std::dec<<" "<<box.visits<<"\n";}
   if(found){++positives;std::cout<<"square "<<side<<" "<<std::hex<<full<<std::dec;
     for(size_t j=0;j<labels.size();j++)std::cout<<" "<<labels[j]<<","<<box.x[j]<<","<<box.y[j]<<","<<box.width[j]<<","<<box.height[j];
     std::cout<<"\n"<<std::flush;}
 }
 std::cout<<"summary "<<low<<" "<<high<<" "<<shard<<" "<<shards<<" "<<area_cases<<" "<<own_balance<<" "<<visits<<" "<<partial<<" "<<positives<<"\n";
 return 0;
}
