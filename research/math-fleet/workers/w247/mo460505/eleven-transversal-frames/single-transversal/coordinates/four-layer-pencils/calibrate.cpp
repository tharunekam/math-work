#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>
struct RowBits{
  std::array<std::uint64_t,3> a{};
  bool any()const{return a[0]||a[1]||a[2];}
  void set(int i){a[i/64]|=std::uint64_t(1)<<(i%64);}
  void reset(int i){a[i/64]&=~(std::uint64_t(1)<<(i%64));}
  RowBits intersect(const RowBits &b)const{
    RowBits c;for(int i=0;i<3;i++)c.a[i]=a[i]&b.a[i];return c;
  }
  int size()const{return std::popcount(a[0])+std::popcount(a[1])+std::popcount(a[2]);}
};
struct PartialCover{
 std::array<RowBits,55> through{};
 std::array<RowBits,143> compatible{};
 std::array<std::uint64_t,143> row{};
 RowBits usable{};std::uint64_t allPoints;int dimension,empty=0;
 PartialCover(const std::vector<std::vector<int>>&rows,int n):allPoints((std::uint64_t(1)<<n)-1),dimension(n){
   int b=0;
   for(const auto &r:rows){
     std::uint64_t m=0;for(int x:r)m|=std::uint64_t(1)<<x;
     row[b]=m;
     if(r.empty())empty++;
     if(m&&r.size()<6){usable.set(b);for(auto z=m;z;z&=z-1)through[std::countr_zero(z)].set(b);}
     b++;
   }
   if(b!=143)throw std::runtime_error("143 rows required");
   for(int i=0;i<143;i++)for(int j=0;j<143;j++)if(!(row[i]&row[j]))compatible[i].set(j);
 }
 int covers(std::uint64_t remain,RowBits available,int count,int cap)const{
    if(!remain)return count<=13&&13-count<=empty;
    if(count==13||std::popcount(remain)>(13-count)*5)return 0;
    RowBits best{};int least=15;
    for(auto s=remain;s;s&=s-1){const int x=std::countr_zero(s);auto options=available.intersect(through[x]);int n=options.size();
      if(!n)return 0;if(n<least){least=n;best=options;}}
    int total=0;for(int part=0;part<3;part++)for(auto u=best.a[part];u;u&=u-1){
      const int pos=64*part+std::countr_zero(u);total+=covers(remain^row[pos],available.intersect(compatible[pos]),count+1,cap-total);
      if(total>=cap)return total;
    }return total;
 }
 bool passes()const{
   std::vector<int> test;for(int i=0;i<143;i++)if(row[i]&&std::popcount(row[i])<6)test.push_back(i);
   std::stable_sort(test.begin(),test.end(),[&](int a,int b){return std::popcount(row[a])>std::popcount(row[b]);});
   for(int i:test){const int need=6-std::popcount(row[i]);
     const int required=empty?1:need;
     if(covers(allPoints^row[i],usable.intersect(compatible[i]),1,required)<required)return false;
   }return true;
 }
};

int main(){
 std::vector<std::vector<int>> rows(143);
 std::array<int,44> degrees{};
 std::array<std::array<int,44>,44> pairCounts{};
 for(auto &r:rows){
   int n;
   if(!(std::cin>>n)||n<0||n>6)return 2;
   for(int i=0;i<n;i++){
     int x;
     if(!(std::cin>>x)||x<0||x>=44||std::find(r.begin(),r.end(),x)!=r.end())return 2;
     degrees[x]++;
     for(int y:r)pairCounts[std::min(x,y)][std::max(x,y)]++;
     r.push_back(x);
   }
 }
 for(int x=0;x<44;x++){
   if(degrees[x]!=13)return 2;
   for(int y=x+1;y<44;y++)if(pairCounts[x][y]!=1)return 2;
 }
 std::string trailing;
 if(std::cin>>trailing)return 2;
 if(!PartialCover(rows,44).passes())return 1;
 std::cout<<"positive 44-point partial cover test passed"<<std::endl;
}
