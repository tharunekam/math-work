#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
using namespace std;
int main(){
  int id,n,k; while(cin>>id>>n>>k){int edge[26][26]={},count[326]={};
    for(int i=0;i<n;i++)for(int j=0;j<i;j++){cin>>edge[i][j];edge[j][i]=edge[i][j];}
    uint64_t tested[26]={},bad[26]={}; int minrare[26]; fill(minrare,minrare+26,999);
    uint32_t old=0; int size=0;
    for(uint32_t i=1;i<(1u<<n);i++){
      uint32_t cur=i^(i>>1),delta=cur^old;int v=__builtin_ctz(delta);
      bool adding=(cur&delta)!=0; uint32_t rest=cur&~delta;
      for(;rest;rest&=rest-1){int u=__builtin_ctz(rest);count[edge[u][v]]+=adding?1:-1;assert(count[edge[u][v]]>=0);}
      size+=adding?1:-1;old=cur;
      if(size>=5){int rare=0;for(int d=0;d<k;d++)rare+=(count[d]>0&&count[d]<=size);++tested[size];bad[size]+=(rare<2);minrare[size]=min(minrare[size],rare);}
    }
    for(int i=5;i<=n;i++)cout<<id<<' '<<i<<' '<<tested[i]<<' '<<bad[i]<<' '<<minrare[i]<<'\n';
  }
}
