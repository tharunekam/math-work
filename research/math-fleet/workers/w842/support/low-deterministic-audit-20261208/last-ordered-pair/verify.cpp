#include <cassert>
#include <fstream>
#include <iostream>
#include <string>
int main() {
  std::ifstream in("input.csv");
  std::string header, row, extra;
  assert(std::getline(in, header) && header == "m,c");
  assert(std::getline(in, row) && row == "11312,606632");
  assert(!std::getline(in, extra));
  constexpr int m=11312, c=606632, a=178, b=3388;
  auto palette=[](int x,int y){return 1+x+y+x*y+(y>=2);};
  assert(palette(a,b)==c);
  assert((a+1)*(b+1)+1==c);
  int divisions=0;
  for(int d=2; d*d<=m-1; ++d){assert((m-1)%d!=0); ++divisions;}
  assert(2+2*a<m && b+1<m-1);
  long long count=0;
  for(int x=0; x<=a; ++x) for(int y=0; y<=b; ++y){
    int p=palette(x,y);
    assert(p!=m && p>=1 && p<=c);
    if(y>=2) assert(p==(x+1)*(y+1)+1);
    else assert(p<=2+2*a);
    ++count;
  }
  std::cout<<"target="<<m<<"\ntotal="<<c<<"\na="<<a<<"\nb="<<b
           <<"\ntrial_divisions="<<divisions<<"\ncount_pairs="<<count
           <<"\nforbidden_hits=0\n";
}
