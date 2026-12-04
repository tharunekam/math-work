#include <algorithm>
#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <vector>
struct Sum {uint64_t s;uint16_t a,b;};
int main(int argc,char**argv){
 if(argc<3)return 2;
 const int H=std::atoi(argv[1]); if(H<3||H>12000)return 2;
 std::vector<uint64_t> cubes(H+1);
 for(int i=0;i<=H;i++)cubes[i]=uint64_t(i)*i*i;
 std::vector<Sum> A;A.reserve(size_t(H)*(H-1)/2);
 for(int b=2;b<H;b++)for(int a=1;a<b;a++) A.push_back({cubes[a]+cubes[b],uint16_t(a),uint16_t(b)});
 std::sort(A.begin(),A.end(),[](const Sum&u,const Sum&v){return u.s<v.s;});
 constexpr int M=9*7*13;
 std::vector<bool> cube(M),pair(M);
 for(int i=0;i<M;i++)cube[uint64_t(i)*i*i%M]=true;
 for(int i=0;i<M;i++)if(cube[i])for(int j=0;j<M;j++)if(cube[j])pair[(i+j)%M]=true;
 for(int ix=2;ix<argc;ix++){
  int D=std::atoi(argv[ix]);if(D<=0||D>1000000)return 2;
  uint64_t hits=0;
  for(int q=1;q<=H;q++){
   uint64_t sum=uint64_t(D)*cubes[q];
   if(sum>3*cubes[H])break;
   int c0=std::max(3,int(std::lower_bound(cubes.begin(),cubes.end(),(sum+2)/3)-cubes.begin()));
   int cmax=std::min(H,int(std::lower_bound(cubes.begin(),cubes.end(),sum)-cubes.begin())-1);
   for(int c=c0;c<=cmax;c++){
    uint64_t s=sum-cubes[c];if(!pair[s%M])continue;
    auto it=std::lower_bound(A.begin(),A.end(),s,[](const Sum&u,uint64_t v){return u.s<v;});
    for(;it!=A.end()&&it->s==s;it++)if(it->b<c&&std::gcd(std::gcd<int>(it->a,it->b),std::gcd(c,q))==1){
     std::cout<<D<<' '<<it->a<<' '<<it->b<<' '<<c<<' '<<q<<'\n';hits++;
    }
   }
  }
  std::cerr<<"D="<<D<<" H="<<H<<" primitive positive triples="<<hits<<"\n";
 }
}
