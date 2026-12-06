#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <unordered_map>
#include <vector>
using namespace std;
vector<array<int,3>> pts; vector<int> pg,extra,fives;
vector<uint32_t> masks; vector<vector<uint32_t>> choices;
unordered_map<uint32_t,int> memo;
uint64_t nodes=0;
int opt(uint32_t u){
 ++nodes;if(!u)return 0;
 auto it=memo.find(u);if(it!=memo.end())return it->second;
 int j=-1,n=9999;
 for(int i=0;i<(int)choices.size();i++)if(u>>i&1){if((int)choices[i].size()<n){n=choices[i].size();j=i;}}
 assert(j>=0&&n>0);int best=100;
 for(auto m:choices[j])best=min(best,1+opt(u&~m));
 return memo[u]=best;
}
int main(){
 for(int a=0;a<3;a++)for(int b=0;b<3;b++)for(int c=0;c<3;c++)if((a?a:b?b:c)==1)pts.push_back({a,b,c});
 for(int m=0;m<8192;m++){
  int k=__builtin_popcount((unsigned)m);
  if(k==3){vector<array<int,3>> q;for(int i=0;i<13;i++)if(m>>i&1)q.push_back(pts[i]);auto a=q[0],b=q[1],c=q[2];int det=a[0]*(b[1]*c[2]-b[2]*c[1])-a[1]*(b[0]*c[2]-b[2]*c[0])+a[2]*(b[0]*c[1]-b[1]*c[0]);(det%3?extra:pg).push_back(m);}
  if(k==5)fives.push_back(m);
 }
 assert(pg.size()==52&&extra.size()==234&&fives.size()==1287);
 vector<uint64_t> five_masks;
 for(int f:fives){uint64_t m=0;for(int i=0;i<52;i++)if((f&pg[i])==pg[i])m|=1ull<<i;assert(m);five_masks.push_back(m);}
 int hist[33]={},maxrows=0,cases=0,common_cases=0,common_options=0;
 for(int a=0;a<52;a++)for(int b=a+1;b<52;b++){
  uint64_t del=(1ull<<a)|(1ull<<b);vector<int> rows;
  for(int i=0;i<1287;i++)if(!(five_masks[i]&~del))rows.push_back(fives[i]);
  assert(rows.size()<32);maxrows=max(maxrows,(int)rows.size());
  masks.clear();choices.assign(rows.size(),{});memo.clear();
  for(int e:extra){uint32_t mask=0;for(int i=0;i<(int)rows.size();i++)if((e&rows[i])==e)mask|=1u<<i;if(mask)masks.push_back(mask);}
  sort(masks.begin(),masks.end());masks.erase(unique(masks.begin(),masks.end()),masks.end());
  for(uint32_t m:masks){bool dominated=false;for(uint32_t n:masks)if(m!=n&&(m&n)==m){dominated=true;break;}if(!dominated)for(int i=0;i<(int)rows.size();i++)if(m>>i&1)choices[i].push_back(m);}
  int minimum=opt((1u<<rows.size())-1);assert(minimum<33);++hist[minimum];++cases;
  if(minimum<=7){
   int shared=pg[a]&pg[b];assert(__builtin_popcount((unsigned)shared)==2);
   vector<int> ua,ub;for(int i=0;i<1287;i++){
    if(five_masks[i]==(1ull<<a))ua.push_back(fives[i]);
    if(five_masks[i]==(1ull<<b))ub.push_back(fives[i]);
   }
   assert(ua.size()==9&&ub.size()==9);
   int both=0;for(int e:extra){
    bool ha=any_of(ua.begin(),ua.end(),[&](int f){return (e&f)==e;});
    bool hb=any_of(ub.begin(),ub.end(),[&](int f){return (e&f)==e;});
    if(ha&&hb){assert((e&shared)==shared);++both;}
   }
   assert(both==9);++common_cases;common_options+=both;
  }
 }
 cout<<"missing_pairs="<<cases<<" maximum_residual_rows="<<maxrows<<" total_nodes="<<nodes<<"\n";
 cout<<"low_minimum_cases="<<common_cases<<" common_options="<<common_options<<" all_common_options_contain_shared_pair=1\n";
 for(int i=0;i<33;i++)if(hist[i])cout<<"minimum_extra="<<i<<" cases="<<hist[i]<<"\n";
}
