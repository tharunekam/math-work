// Independent four-symbol exact reachability check for two white diagonal boundaries.
#include <cstdint>
#include <iostream>
#include <set>
#include <string>
#include <vector>
#include <unordered_set>
int main(int argc,char**argv){
 const int d=std::stoi(argv[1]), stop=std::stoi(argv[2]);
 std::unordered_set<std::string> states;
 states.emplace(d,char(2));
 std::cout << "lag " << d << "\n";
 for(int w=1;w<=stop;++w){
   std::unordered_set<std::string> next;
   for(const auto& left:states){
     // The two starts 0 and 2 stay two apart. z is the initial-zero orbit.
     int z=0;std::string word(d,0);
     for(int t=0;t<d;++t){
       word[t]=char(z);
       const int l=left[t];
       if(l==0)z=(4-z)&3;
       else if(l==1)z=(z+3)&3;
       else z=(3-z)&3;
     }
     if(z&1)continue;
     next.insert(word);
     for(auto& value:word)value=char(value^2);
     next.insert(std::move(word));
   }
   std::cout << w << " " << next.size() << "\n";
   if(next.empty())return 0;
   if(next.size()>20000)return 3;
   states.swap(next);
 }
 return 4;
}
