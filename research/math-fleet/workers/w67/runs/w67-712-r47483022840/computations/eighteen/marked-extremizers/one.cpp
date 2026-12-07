#include <array>
#include <bit>
#include <fstream>
#include <iostream>
#include <string>
#include <stdexcept>
using Mask=unsigned;
int main(int argc,char**argv){
 if(argc!=3)return 2;int n=std::stoi(argv[1]),k=std::stoi(argv[2]);
 std::string word;int index=0;unsigned long long flags=0,skeletons=0;
 while(std::getline(std::cin,word)){
  std::array<std::array<Mask,20>,20> link{};int pos=0;
  for(int a=0;a<n;a++)for(int b=a+1;b<n;b++)for(int c=b+1;c<n;c++){
   char bit=word.at(pos++);if(bit=='0')continue;if(bit!='1')throw std::invalid_argument("bit");
   for(auto v:std::array<std::array<int,3>,3>{{{a,b,c},{b,c,a},{c,a,b}}}){
    link[v[0]][v[1]]|=1u<<v[2];link[v[1]][v[0]]|=1u<<v[2];
   }
  }
  unsigned long long before=flags;
  for(int i=0;i<n;i++){
   for(Mask s=(1u<<k)-1;s<1u<<n;){
    if(!(s>>i&1)){
     int twice=0;for(Mask m=s;m && twice<=2;m&=m-1)twice+=std::popcount(s&link[i][std::countr_zero(m)]);
     if(twice<=2){
      if(!twice)throw std::logic_error("unexpected independent set");flags++;
      if(flags<=10)std::cout<<index<<'\t'<<i<<'\t'<<s<<'\t'<<word<<'\n';
     }
    }
    Mask lo=s&-s,next=s+lo;s=next|((next^s)/lo>>2);
   }
  }
  skeletons+=(flags!=before);index++;
 }
 std::cerr<<"parents="<<index<<" flagged_parents="<<skeletons<<" one_edge_flags="<<flags<<"\n";
}
