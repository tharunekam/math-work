#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;
int n, k, label[26][26], freq[326], hist[326], chosen[26];
uint64_t tested[26], bad[26]; int minrare[26];
void dfs(int start, int size) {
  if(size>=5) {
    int rare=0; for(int i=1;i<=size;i++) rare+=hist[i];
    ++tested[size]; minrare[size]=min(minrare[size],rare);
    if(rare<2) ++bad[size];
  }
  for(int v=start;v<n;v++) {
    for(int i=0;i<size;i++){int &f=freq[label[v][chosen[i]]]; --hist[f]; ++f; ++hist[f];}
    chosen[size]=v; dfs(v+1,size+1);
    for(int i=0;i<size;i++){int &f=freq[label[v][chosen[i]]]; --hist[f]; --f; ++hist[f];}
  }
}
int main(){
  int id; while(cin>>id>>n>>k){assert(n<=25 && k<=325); for(int i=0;i<n;i++) for(int j=0;j<i;j++){cin>>label[i][j];assert(label[i][j]>=0 && label[i][j]<k);}
    fill(freq,freq+326,0); fill(hist,hist+326,0); hist[0]=k;
    fill(tested,tested+26,0);fill(bad,bad+26,0);fill(minrare,minrare+26,999);
    dfs(0,0); assert(hist[0]==k); for(int i=5;i<=n;i++) cout<<id<<' '<<i<<' '<<tested[i]<<' '<<bad[i]<<' '<<minrare[i]<<'\n';
  }
}
