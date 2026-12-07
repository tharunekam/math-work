#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <string>
#include <vector>
using namespace std;
using Mat=array<array<int,10>,10>;
int rank3(Mat G,int n){
 int r=0;
 for(int j=n-1;j>=0;j--){
  int k=r;while(k<n && !G[k][j])k++;
  if(k==n)continue;
  swap(G[r],G[k]);
  for(int i=r+1;i<n;i++){
   int mul=(3-G[i][j])*G[r][j]%3;
   for(int h=0;h<=j;h++)G[i][h]=(G[i][h]+mul*G[r][h])%3;
  }
  r++;
 }
 return r;
}
int main(int argc,char**argv){
 string d=argv[1];ifstream input(d+"/five-max-284-sign-input.txt"), recorded(d+"/five-max-284-sign-results.txt"), core(d+"/five-max-284-signed-core.tsv");
 array<vector<pair<int,vector<int>>>,220> expected;
 vector<vector<int>> blocks[220];int n,sz=0;
 while(input>>n){blocks[sz].resize(n,vector<int>(4));for(auto&row:blocks[sz])for(auto&v:row)input>>v;sz++;}
 int i,r,word;
 while(core>>i>>r>>word){
  vector<int> signs(blocks[i].size()); for(auto&v:signs)core>>v;
  expected[i].push_back({r,signs});
 }
 assert(sz==220);uint64_t assignments=0,qualified=0;
 for(int s=0;s<220;s++){
  auto B=blocks[s];n=B.size();
  vector<pair<int,int>> links;
  for(int j=n-1;j>=0;j--)for(int k=3;k>=0;k--)links.push_back({j,B[j][k]});
  vector<int> parent(27);iota(parent.begin(),parent.end(),0);
  auto root=[&](int x){while(x!=parent[x])x=parent[x];return x;};
  vector<vector<int>> tree(27);
  vector<pair<int,int>> free;
  for(auto[j,p]:links){
   int a=root(17+j),b=root(p);
   if(a==b)free.push_back({j,p});
   else{parent[a]=b;tree[17+j].push_back(p);tree[p].push_back(17+j);}
  }
  // Normalize each published sparse sign assignment to our reversed tree.
  map<int,int> normalized;
  for(auto&[rank,plus]:expected[s]){
   vector<int> g(27,-1);
   for(int i=0;i<27;i++)if(g[i]<0){
    vector<int> Q{i};g[i]=0;
    for(size_t k=0;k<Q.size();k++)for(int t:tree[Q[k]])if(g[t]<0){
     int a=min(t,Q[k]),b=max(t,Q[k])-17;
     g[t]=g[Q[k]] ^ ((plus[b]>>a&1)==0); Q.push_back(t);
    }
   }
   int code=0;
   for(int k=0;k<(int)free.size();k++){
    auto[j,p]=free[k];code|=(g[17+j]^g[p]^((plus[j]>>p&1)==0))<<k;
   }
   assert(normalized.emplace(code,rank).second);
  }
  int ref_id,ref_n,ref_g;recorded>>ref_id>>ref_n>>ref_g;
  assert(ref_id==s && ref_n==n && ref_g==(int)free.size());
  array<uint64_t,11> histogram{},ref{};
  for(auto&x:ref)recorded>>x;
  int count=1<<free.size();assignments+=count;
  Mat shared{};
  for(int i=0;i<n;i++)for(int j=0;j<i;j++){
   shared[i][j]=-1;for(int a:B[i])for(int b:B[j])if(a==b){assert(shared[i][j]==-1);shared[i][j]=a;}
  }
  for(int code=0;code<count;code++){
   array<int,10> minus{};
   for(int k=0;k<(int)free.size();k++)if(code>>k&1){auto[j,p]=free[k];minus[j]|=1<<p;}
   Mat G{};
   for(int i=0;i<n;i++){G[i][i]=1;for(int j=0;j<i;j++)if(shared[i][j]>=0){
    int val=1+((minus[i]^minus[j])>>shared[i][j]&1);G[i][j]=G[j][i]=val;
   }}
   int r=rank3(G,n);histogram[r]++;
   if(r<=5){auto iter=normalized.find(code);assert(iter!=normalized.end() && iter->second==r);normalized.erase(iter);qualified++;}
  }
  assert(normalized.empty() && histogram==ref);
 }
 cout<<"gauge classes "<<assignments<<" gram rank at most five "<<qualified<<" templates "<<sz<<"\n";
}
