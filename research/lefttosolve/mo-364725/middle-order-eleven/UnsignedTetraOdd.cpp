// All binary tetrahedral cycles with <=14 facets on <=9 points admit
// a signed same-support integral lift. Choose an apex of maximum degree.
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>
#include <unordered_set>
using U=std::uint64_t;
struct Tetra { unsigned mask; U bd; std::array<int,4> triangle,sign; };
struct Check {
 std::vector<Tetra> tetra;
 std::array<int,12> sel{};
 int cap; unsigned long long nonunit=0;
 std::array<unsigned long long,21> seen{}, tests{};
 std::array<int,512> id{};
 unsigned long long visits=0;
 Check(int cap):cap(cap) {
  int k=0;for(unsigned t=0;t<256;t++)if(std::popcount(t)==3)id[t]=k++;
  for(unsigned t=0;t<256;t++)if(std::popcount(t)==4){
   Tetra tc{};tc.mask=t;int j=0;
   for(unsigned bits=t;bits;bits&=bits-1){
    int r=id[t^(bits&-bits)];tc.triangle[j]=r;tc.sign[j]=j%2?-1:1;
    tc.bd|=U(1)<<r;j++;
   }tetra.push_back(tc);
  }
 }
 bool sign_lift(int g) const {
  for(int m=0;m<(1<<(g-1));m++){
   std::array<int,56> bd{};
   for(int j=0;j<g;j++){
    const auto& t=tetra[sel[j]];int mult=j>0 && (m & (1<<(j-1))) ? -1 : 1;
    for(int k=0;k<4;k++)bd[t.triangle[k]]+=mult*t.sign[k];
   }
   bool good=true;for(auto x:bd)if(x>1||x< -1){good=false;break;}
   if(good)return true;
  }return false;
 }
 void run(int g,int j,int lo,U boundary) {
  if(j==g){
   visits++;int w=g+std::popcount(boundary);
   if(w>cap||9*g>5*w || !(w&1) || w<15)return;
   seen[w]++;
   if(!sign_lift(g)){
    nonunit++;if(nonunit<=100000){ std::cout<<"unsigned "<<w<<" "<<g;for(int i=0;i<g;i++)std::cout<<" "<<tetra[sel[i]].mask;std::cout<<"\n";}return;
   }tests[w]++;return;
  }
  if(int(std::popcount(boundary))>cap-g+4*(g-j))return;
  for(int i=lo;i<=(int)tetra.size()-(g-j);i++){
   sel[j]=i;run(g,j+1,i+1,boundary^tetra[i].bd);
  }
 }
};
int main(int argc,char**argv){
 if(argc!=2)return 2;
 int cap=std::atoi(argv[1]); if(cap<15||cap>17)return 3;Check c(cap);
 for(int g=1;9*g<=5*cap;g++){c.sel[0]=0;c.run(g,1,1,c.tetra[0].bd);}
 std::cout<<"terminal cone bases (including nonqualifying) "<<c.visits<<"\n";
 for(int w=1;w<=cap;w++)if(c.seen[w])std::cout<<w<<" "<<c.seen[w]<<" "<<c.tests[w]<<"\n";
 std::cout<<"unsigned total "<<c.nonunit<<"\n";
}
