// Exhaust every 0..4-hole extension of every still-realizable smaller square.
// Imported point oracle is Sun's frozen four-corner.cpp (885eb7a7). No input masks or hole lists.
#include <fstream>
#include <string>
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

struct Census {
    Oracle oracle;
    vector<Id> next;
    vector<unsigned> added;
    unordered_map<Id,bool> feasible;
    array<unsigned long long,5> attempted{}, kept{};
    int k;
    explicit Census(int side, int prior):oracle(side),k(side) {
        for(int r=0;r<min(16,side);++r) for(int c=0;c<min(16,side);++c)
            if(r>=prior||c>=prior) added.push_back(16*r+c);
    }
    static Id pack(array<unsigned,4> a, unsigned n) {
        sort(a.begin(),a.begin()+n);
        Id val=Id(n)<<32;
        for(unsigned i=0;i<n;++i) val|=Id(a[i])<<(8*i);
        return val;
    }
    void extensions(array<unsigned,4>& shape,unsigned n,unsigned start) {
        ++attempted[n];
        Id word=pack(shape,n);
        array<unsigned,4> transposed{};
        for(unsigned i=0;i<n;++i)transposed[i]=16*(shape[i]%16)+shape[i]/16;
        Id canonical=min(word,pack(transposed,n));
        auto [it,fresh]=feasible.emplace(canonical,false);
        if(fresh)it->second=oracle.test(canonical);
        if(it->second){++kept[n];next.push_back(word);}
        if(n<4)for(unsigned i=start;i<added.size();++i){
            shape[n]=added[i];extensions(shape,n+1,i+1);
        }
    }
    void run(vector<Id> const& old) {
        for(Id t:old){
            unsigned n=t>>32;
            array<unsigned,4> shape{};
            for(unsigned i=0;i<n;++i)shape[i]=255&(t>>(8*i));
            extensions(shape,n,0);
        }
        cerr<<"SIDE "<<k<<" tries";for(auto x:attempted)cerr<<" "<<x;
        cerr<<" keeps";for(auto x:kept)cerr<<" "<<x;
        cerr<<" local "<<feasible.size()<<" dfs "<<oracle.nodes<<endl;
    }
};
int main(int argc,char**argv){
    assert(argc==2);
    vector<Id> active{0};int prev=0;
    for(int k:{3,5,7,9,11,13,15,17}){
        Census c(k,prev);c.run(active);active=move(c.next);prev=k;
        sort(active.begin(),active.end());
        assert(adjacent_find(active.begin(),active.end())==active.end());
    }
    // Sun's packed table order is lexicographic by four increasing cell IDs.
    sort(active.begin(),active.end(),[](Id a,Id b){
        if((a>>32)!=(b>>32))return a>>32<b>>32;
        for(int i=0;i<int(a>>32);++i){
            unsigned x=(a>>(8*i))&255,y=(b>>(8*i))&255;
            if(x!=y)return x<y;
        }
        return false;
    });
    ofstream out(argv[1]);
    for(Id a:active){
        unsigned n=a>>32;out<<n;
        for(unsigned i=0;i<n;++i)out<<" "<<((a>>(8*i))&255);
        out<<"\n";
    }
}
