#include <algorithm>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <string>
#include <vector>
using namespace std;
int main(int argc,char**argv){ifstream f(argv[1]);int m,phase,D;string ratio;cout<<"model,n,subsets,counterexamples\n";while(f>>m>>phase>>ratio>>D){int N=2*m+1;vector<vector<int>> a(N,vector<int>(N));for(auto& row:a)for(auto& v:row)assert(bool(f>>v));if(m>10)continue;for(int n:{9,10}){if(n>N)continue;uint64_t total=0,hits=0;for(uint64_t mask=(1ull<<n)-1;mask<(1ull<<N);){vector<int> pts,cnt(D+1);for(int i=0;i<N;++i)if(mask>>i&1)pts.push_back(i);for(int i=0;i<n;++i)for(int j=0;j<i;++j)++cnt[a[pts[i]][pts[j]]];int rare=0;for(int c=1;c<=D;++c)rare+=cnt[c]>0&&cnt[c]<=n;++total;hits+=rare<=1;uint64_t c=mask&-mask,r=mask+c;mask=(((r^mask)>>2)/c)|r;}cout<<m<<"/"<<phase<<"/"<<ratio<<","<<n<<","<<total<<","<<hits<<"\n";}}}
