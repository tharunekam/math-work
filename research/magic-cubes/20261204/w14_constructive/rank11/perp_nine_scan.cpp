#include <cstdint>
#include <algorithm>
#include <array>
#include <cstdlib>
#include <iostream>
#include <numeric>
using u64=std::uint64_t;
int main(int argc,char**argv){
 std::ios::sync_with_stdio(false);std::cin.tie(nullptr);if(argc!=2)return 1;
 int h=std::atoi(argv[1]),id,tag;std::array<u64,10> c;u64 charts=0,tested=0,hits=0;
 while(std::cin>>id>>tag){
  for(auto& a:c)std::cin>>a;charts++;
  for(int z=0;z<=h;z++)for(int y=(z?-h:0);y<=h;y++){
   if(!z&&!y){if(!c[0]){std::cout<<id<<' '<<tag<<" 1 0 0"<<std::endl;hits++;}continue;}
   u64 a=(c[1]*y+c[2]*z),b=(c[3]*y+c[4]*z)*y+c[5]*z*z,k=((c[6]*y+c[7]*z)*y+c[8]*z*z)*y+c[9]*z*z*z;
   int start=-h;u64 x=start,f=((c[0]*x+a)*x+b)*x+k,f1=c[0]*(3*x*x+3*x+1)+a*(2*x+1)+b,f2=c[0]*(6*x+6)+2*a,f3=6*c[0];tested+=2*h+1;
   for(;start<=h;start++){if(!f&&std::gcd(start,std::gcd(y,z))==1){std::cout<<id<<' '<<tag<<' '<<start<<' '<<y<<' '<<z<<std::endl;hits++;}f+=f1;f1+=f2;f2+=f3;}
  }
  if(charts%72900==0)std::cerr<<"completed charts "<<charts<<" congruence hits "<<hits<<std::endl;
 }
 std::cerr<<"finished charts "<<charts<<" height "<<h<<" signed primitive candidates among modular evaluations "<<tested<<" congruence hits "<<hits<<std::endl;
}
