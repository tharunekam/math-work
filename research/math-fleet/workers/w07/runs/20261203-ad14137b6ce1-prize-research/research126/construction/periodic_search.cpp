#include <algorithm>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <vector>
using namespace std;
int main(int argc,char**argv){
int maxm=argc>1?atoi(argv[1]):20;
for(int m=2;m<=maxm;m++){
  vector<int> units;
  for(int j=1;j<=m;j++)if(gcd(j,m)==1)units.push_back(j);
  uint64_t lim=1ULL<<m; uint64_t bestset=0;
  vector<uint64_t> sumset(lim);
  double best=100;
  for(uint64_t a=1;a<lim;a++){
    int j=__builtin_ctzll(a); uint64_t b=a&(a-1);
    uint64_t t=sumset[b]|(((a<<j)|(a>>(m-j)))&(lim-1)); sumset[a]=t;
    double avg=0;for(auto u:units){int k=1;while(!(t&(1ULL<<(k*u%m))))k++;avg+=1./k;}
    double val=avg*m/(units.size()*__builtin_popcountll(a));
    if(val<best-1e-12)best=val,bestset=a;
  }
  cout<<m<<" "<<best<<" ";for(int i=0;i<m;i++)if((bestset>>i)&1)cout<<i<<",";cout<<endl;
}
}
