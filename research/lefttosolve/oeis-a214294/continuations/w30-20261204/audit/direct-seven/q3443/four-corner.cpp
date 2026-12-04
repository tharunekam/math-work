#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <unordered_map>
#include <vector>
using namespace std;
using Id=uint64_t; using Pattern=uint32_t;
struct Oracle {
 unsigned k,w; vector<array<int,5>> shapes;vector<vector<int>> near;vector<int> occ,ban,available,core;
 Id nodes=0;
 Oracle(unsigned n):k(n),w(k+2),near(w*w),occ(w*w),available(w*w) {
  for(unsigned r=0;r<k;r++)for(unsigned c=0;c<k;c++)core.push_back(r*w+c);
  for(unsigned r=0;r<k;r++)for(unsigned c=0;c<k;c++)for(unsigned a:{0u,2u})for(unsigned b:{0u,2u}){
   array<int,5> temp;unsigned h=0;bool touch=false;
   for(unsigned i=0;i<3;i++)for(unsigned j=0;j<3;j++)if(i==a||j==b){int pos=(r+i)*w+c+j;temp[h++]=pos;touch|=(r+i<k && c+j<k);}
   if(!touch)continue;int id=shapes.size();shapes.push_back(temp);for(int p:temp)near[p].push_back(id);
  }
  ban.resize(shapes.size());for(unsigned p=0;p<near.size();p++)available[p]=near[p].size();
 }
 void mark(int p,int delta){
  occ[p]+=delta;for(int t:near[p]){int old=ban[t];ban[t]+=delta;if(old==0||ban[t]==0)for(int q:shapes[t])available[q]-=delta;}
 }
 bool search(){
  nodes++;int pivot=-1,best=100;for(int p:core)if(!occ[p]&&available[p]<best){pivot=p;best=available[p];if(!best)return false;}
  if(pivot<0)return true;
  for(int t:near[pivot])if(!ban[t]){for(int p:shapes[t])mark(p,1);bool res=search();for(int p:shapes[t])mark(p,-1);if(res)return true;}
  return false;
 }
 bool test(Id signature){
  int n=signature>>32;Pattern p=signature;vector<int> holes;for(int i=0;i<n;i++){int v=p&255;p>>=8;holes.push_back((v>>4)*w+(v&15));}
  for(int v:holes)mark(v,1);bool res=search();for(int v:holes)mark(v,-1);return res;
 }
};
Id profile(Pattern p,int k){
 array<unsigned,4> a{},b{};int n=0;for(int i=0;i<4;i++){unsigned v=p&255;p>>=8;unsigned r=v>>4,c=v&15;if(r<k&&c<k){a[n]=v;b[n++]=16*c+r;}}
 sort(a.begin(),a.begin()+n);sort(b.begin(),b.begin()+n);Id x=0,y=0;for(int i=0;i<n;i++){x|=Id(a[i])<<(8*i);y|=Id(b[i])<<(8*i);}
 return (Id(n)<<32)|min(x,y);
}
int main(){
 vector<Id> membership(256);for(auto &x:membership)cin>>x;Id full=(Id(1)<<60)-1;vector<Pattern> active;
 for(unsigned i=0;i<256;i++)for(unsigned j=i+1;j<256;j++)for(unsigned z=j+1;z<256;z++){
  Id miss=full&~(membership[i]|membership[j]|membership[z]);for(unsigned w=z+1;w<256;w++)if((membership[w]&miss)==miss)active.push_back(i+(j<<8)+(z<<16)+(w<<24));}
 assert(active.size()==674284);auto start=chrono::steady_clock::now();
 for(int n:{3,5,7,9,11,13,15,17}){
  Oracle oracle(n);vector<Pattern> keep;unordered_map<Id,bool> memo;size_t survivors=0;
  for(auto p:active){Id s=profile(p,n);auto [it,isnew]=memo.emplace(s,false);if(isnew)it->second=oracle.test(s);
   if(it->second)keep.push_back(p);}
  active.swap(keep);cout<<"LAYER "<<n<<" "<<active.size()<<" tests "<<memo.size()<<" nodes "<<oracle.nodes<<" seconds "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;
 }cout<<"TABLE ";for(auto p:active)cout<<p<<",";cout<<endl;
}
