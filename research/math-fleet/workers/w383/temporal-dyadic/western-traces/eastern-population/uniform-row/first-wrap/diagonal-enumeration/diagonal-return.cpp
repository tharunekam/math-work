// Exact section return times for the truncated two-row Rule 30 diagonal recurrence.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <set>
#include <vector>
int main(int argc,char**argv){
 const int width=std::stoi(argv[1]);
 const uint32_t limit=1u<<width, mask=limit-1;
 std::vector<bool> visited(limit);
 std::vector<std::pair<uint32_t,std::set<uint32_t>>> periods;
 uint32_t largest=1;uint64_t states=0;
 for(uint32_t init=1;init<limit;init+=2){
  if(visited[init])continue;
  uint32_t a=0,b=init,t=0;std::vector<uint32_t> hits;
  do{
   if(!a){visited[b]=true;hits.push_back(t);}
   a=(a^((a|b)<<1))&mask;
   b=(b^(a|(b<<1)))&mask;
   ++t;
  }while(a||b!=init);
  if((t&(t-1))!=0)return 2;
  largest=std::max(largest,t);states+=t;
  std::set<uint32_t> diffs;
  for(uint32_t x:hits)for(uint32_t y:hits)diffs.insert((x-y)&(t-1));
  periods.emplace_back(t,std::move(diffs));
 }
 std::vector<bool> allowed(largest);
 for(const auto&[period,diffs]:periods)for(auto d:diffs)
  for(uint32_t i=d;i<largest;i+=period)allowed[i]=true;
 uint32_t empty=0,maximum=0;
 for(auto a:allowed){if(a)empty=0;else maximum=std::max(maximum,++empty);}
 std::cout<<"width="<<width<<" orbits="<<periods.size()<<" traversed="<<states<<" period="<<largest
  <<" allowed="<<std::count(allowed.begin(),allowed.end(),true)<<" longest_gap="<<maximum<<"\n";
 if(argc==3){for(uint32_t i=0;i<largest;i++)if(allowed[i])std::cout<<i<<" ";std::cout<<"\n";}
}
