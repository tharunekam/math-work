#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>
#include <stdexcept>
using Mask=unsigned;
int main(){
 constexpr int n=12;
 std::string word;std::uint64_t parents=0,inside=0,outside=0;
 while(std::getline(std::cin,word)){
  Mask link[n][n]{};int d[n]{},j=0,E=0;
  for(int a=0;a<n;a++)for(int b=a+1;b<n;b++)for(int c=b+1;c<n;c++){
   if(word.at(j++)=='0')continue;E++;d[a]++;d[b]++;d[c]++;
   link[a][b]|=1u<<c;link[a][c]|=1u<<b;link[b][a]|=1u<<c;link[b][c]|=1u<<a;link[c][a]|=1u<<b;link[c][b]|=1u<<a;
  }
  if(E<133||E>135)continue;parents++;
  for(int c=0;c<n;c++){
   std::vector<Mask>ind{0};for(int v=0;v<n;v++)if(v!=c){
    const auto size=ind.size();for(std::size_t k=0;k<size;k++)if(!(ind[k]&link[c][v]))ind.push_back(ind[k]|(1u<<v));
   }
   for(Mask t:ind){
    int p=std::popcount(t),markedNeighbor=p==5;
    if(markedNeighbor){if(d[c]+6<40)continue;inside++;}
    else if(p==6&&E==133){if(d[c]+11<40)continue;outside++;}
    else continue;
    std::cout<<word<<' '<<c<<' '<<t<<' '<<markedNeighbor<<'\n';
   }
  }
 }
 std::cerr<<"parents="<<parents<<" five_inside="<<inside<<" six_outside="<<outside<<"\n";
}
