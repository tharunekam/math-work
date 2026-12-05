// Verify cone leaves by direct trilinear evaluation on explicit generator rays.
#include <algorithm>
#include <array>
#include <cstddef>
#include <cstdint>

namespace {
using Ray = std::array<long long,5>;
using Cone = std::array<Ray,5>;
struct Checker {
  int tensor[5][5][5]{};
  const uint8_t* data;
  size_t size, pos=0;
  int limit;
  bool verify_leaf(const Cone& rays) const {
    for (int a=0;a<5;a++) for(int b=a;b<5;b++) for(int c=b;c<5;c++) {
      __int128_t s=0;
      for(int i=0;i<5;i++)if(rays[a][i])for(int j=0;j<5;j++)if(rays[b][j]){
        long long dot=0;
        for(int k=0;k<5;k++)dot+=tensor[i][j][k]*rays[c][k];
        s+=static_cast<__int128_t>(rays[a][i])*rays[b][j]*dot;
      }
      if(s<0)return false;
    }
    return true;
  }
  bool verify(Cone& cone,int depth) {
    if(pos>=size || depth>limit)return false;
    int code=data[pos++];
    if(!code)return verify_leaf(cone);
    int p=(code-1)/5,q=(code-1)%5;
    if(p>=q || q>=5 || depth==limit)return false;
    Cone first=cone,second=cone;
    for(int i=0;i<5;i++){
      first[p][i]=cone[p][i]+cone[q][i];
      second[q][i]=first[p][i];
    }
    return verify(first,depth+1) && verify(second,depth+1);
  }
};
}
extern "C" int leafcheck(uint32_t mask,const uint8_t* data,size_t size,int limit) {
  if(!size || limit<0 || limit>24)return 0;
  Checker checker{};
  checker.data=data;checker.size=size;checker.limit=limit;
  int index=0;
  for(int a=0;a<5;a++)for(int b=a;b<5;b++)for(int c=b;c<5;c++){
    bool active=(a<c) && (mask&(1u<<index));
    if(a<c)index++;
    std::array<int,3> p{a,b,c};
    do {checker.tensor[p[0]][p[1]][p[2]]=active?-4:5;}
    while(std::next_permutation(p.begin(),p.end()));
  }
  Cone cone{};
  for(int col=0;col<5;col++)for(int i=0;i<=col;i++)cone[col][i]=1;
  return checker.verify(cone,0) && checker.pos==size;
}