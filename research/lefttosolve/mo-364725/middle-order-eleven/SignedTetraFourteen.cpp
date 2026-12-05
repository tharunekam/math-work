// All binary tetrahedral cycles with <=14 facets on <=9 points admit
// a signed same-support integral lift. Choose an apex of maximum degree.
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>
using U=std::uint64_t;
struct Tetra { unsigned mask; U bd; std::array<int,4> triangle,sign; };
struct Check {
 std::vector<Tetra> tetra;
 std::array<int,8> sel{};
 std::array<unsigned long long,15> seen{}, tests{};
 std::array<int,512> id{};
 unsigned long long visits=0;
 Check() {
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
   if(w>14||9*g>5*w)return;
   seen[w]++;
   if(!sign_lift(g)){
    std::cerr<<"failed weight "<<w<<" faces";for(int i=0;i<g;i++)std::cerr<<" "<<tetra[sel[i]].mask;
    std::cerr<<"\n";std::exit(1);
   }tests[w]++;return;
  }
  if(int(std::popcount(boundary))>14-g+4*(g-j))return;
  for(int i=lo;i<=(int)tetra.size()-(g-j);i++){
   sel[j]=i;run(g,j+1,i+1,boundary^tetra[i].bd);
  }
 }
};
int main(){
 Check c;
 for(int g=1;g<=7;g++){c.sel[0]=0;c.run(g,1,1,c.tetra[0].bd);}
 std::cout<<"terminal cone bases (including nonqualifying) "<<c.visits<<"\n";
 for(int w=1;w<=14;w++)if(c.seen[w])std::cout<<w<<" "<<c.seen[w]<<" "<<c.tests[w]<<"\n";
}
