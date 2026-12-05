#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;
using U=uint64_t;
vector<int> pairs, triples, lowpairs, lowtriples;
vector<vector<U>> matchings(4);
vector<int> used(7), cap(21), lp(6);
array<U,4> mm{};
array<U,6> inside{};
vector<U> triPair(21);
int x, target, lowset;
U forced;
long long matchrows, evenrows, completions, passed;
int pop(U a){return __builtin_popcountll(a);}
void make_match(int j,int vertices,U m){
 matchings[pop(m)].push_back(m);
 if(pop(m)==3)return;
 for(int i=j;i<21;i++)if(!(pairs[i]&vertices))make_match(i+1,vertices|pairs[i],m|(1ULL<<i));
}
U forcedFor(int l){
 U mask=0;int a=__builtin_ctz((unsigned)lowpairs[l]),b=__builtin_ctz((unsigned)(lowpairs[l]&(lowpairs[l]-1)));
 U blocked=mm[a]|mm[b];
 for(int i=0;i<35;i++)if(!(triples[i]&lp[l])){
  bool yes=false;for(int j=0;j<21;j++)if((blocked>>j&1)&&((triples[i]&pairs[j])==pairs[j])){yes=true;break;}
  if(!yes)mask|=1ULL<<i;
 }
 return mask;
}
void finish(){
 ++completions;
 // Every five-set with two high and three low vertices must already be covered.
 for(int q:lowtriples)if(!(lowset>>(find(lowtriples.begin(),lowtriples.end(),q)-lowtriples.begin())&1)){
  for(int j=0;j<21;j++){
   bool yes=false;for(int a=0;a<4;a++)if((q>>a&1)&&(mm[a]>>j&1)){yes=true;break;}
   if(!yes)for(int l=0;l<6;l++)if((q&lowpairs[l])==lowpairs[l] && (lp[l]&pairs[j])){yes=true;break;}
   if(!yes)return;
  }
 }
 // For three high and two low, force a high triple if no mixed triple covers it.
 U f=0;for(int l=0;l<6;l++){f|=forcedFor(l);if(pop(f)>target)return;}
 for(int j=0;j<21;j++)if(pop(f&triPair[j])>cap[j])return;
 ++passed;
}
void assign(int h){
 if(h==7){finish();return;}
 int left=15^used[h];int cnt=pop(left);
 if(!cnt){assign(h+1);return;}
 if(cnt==2){int l=find(lowpairs.begin(),lowpairs.end(),left)-lowpairs.begin();lp[l]|=1<<h;assign(h+1);lp[l]^=1<<h;return;}
 assert(cnt==4);
 for(int l=0;l<6;l++)if(lowpairs[l]&1){int m=find(lowpairs.begin(),lowpairs.end(),15^lowpairs[l])-lowpairs.begin();lp[l]|=1<<h;lp[m]|=1<<h;assign(h+1);lp[l]^=1<<h;lp[m]^=1<<h;}
}
void core(int a,const array<int,4>& counts){
 if(a==4){++matchrows;for(int v:used)if(pop(v)%2)return;++evenrows;assign(0);return;}
 // By permuting the high vertices, the first low matching may be fixed.
 int end=matchings[counts[a]].size();if(a==0)end=1;
 for(int i=0;i<end;i++){
  U m=matchings[counts[a]][i];bool ok=true;int touched=0;
  for(int j=0;j<21;j++)if(m>>j&1){if(cap[j]==0){ok=false;break;}touched|=pairs[j];}
  if(!ok)continue;
  mm[a]=m;for(int j=0;j<21;j++)if(m>>j&1)--cap[j];
  for(int h=0;h<7;h++)if(touched>>h&1)used[h]|=1<<a;
  core(a+1,counts);
  for(int h=0;h<7;h++)if(touched>>h&1)used[h]^=1<<a;
  for(int j=0;j<21;j++)if(m>>j&1)++cap[j];
 }
}
int main(){
 for(int m=0;m<128;m++){if(pop(m)==2)pairs.push_back(m);if(pop(m)==3)triples.push_back(m);}
 for(int m=0;m<16;m++){if(pop(m)==2)lowpairs.push_back(m);if(pop(m)==3)lowtriples.push_back(m);}
 for(int j=0;j<21;j++)for(int i=0;i<35;i++)if((triples[i]&pairs[j])==pairs[j])triPair[j]|=1ULL<<i;
 make_match(0,0,0);cout<<"matchings";for(auto &m:matchings)cout<<" "<<m.size();cout<<"\n";
 for(x=0;x<=4;x++){
  // All x-subsets of the four low triples are isomorphic; take the first x.
  lowset=(1<<x)-1;target=14-x;array<int,4> counts{};
  for(int i=0;i<x;i++)for(int a=0;a<4;a++)if(lowtriples[i]>>a&1)++counts[a];
  fill(cap.begin(),cap.end(),2);matchrows=evenrows=completions=passed=0;core(0,counts);
  cout<<"x "<<x<<" matching rows "<<matchrows<<" even "<<evenrows<<" completions "<<completions<<" passed "<<passed<<endl;
 }
}
