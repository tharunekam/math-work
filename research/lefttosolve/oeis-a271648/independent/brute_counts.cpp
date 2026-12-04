// Literal enumeration of all permutations of lengths 3, 5, 7, and 9.
// Independently tests deletion of exactly three positions for the repeated
// 21 pattern. It imports neither transfer states nor published counts.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <vector>
using namespace std;
bool hasPattern(const vector<int>& p,int n){
  int N=(int)p.size();
  for(int a=0;a<N;a++)for(int b=a+1;b<N;b++)for(int c=b+1;c<N;c++){
    vector<int> v;for(int i=0;i<N;i++)if(i!=a&&i!=b&&i!=c)v.push_back(p[i]);
    bool good=true;int last=-1;
    for(int k=0;k<n;k++){
      int hi=v[2*k],lo=v[2*k+1];
      if(!(last<lo&&lo<hi)){good=false;break;}
      last=hi;
    }
    if(good)return true;
  }
  return false;
}
int main(){
  for(int n=0;n<=3;n++){
    vector<int> p(2*n+3);iota(p.begin(),p.end(),0);
    uint64_t total=0,count=0;
    do{total++;if(hasPattern(p,n))count++;}while(next_permutation(p.begin(),p.end()));
    cout<<"n="<<n<<" length="<<p.size()<<" permutations="<<total<<" hosts="<<count<<'\n';
  }
}
