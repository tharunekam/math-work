#include <array>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;
using A=array<uint32_t,4>;
uint64_t counts[5][5];uint32_t M;
vector<vector<A>> G;
int type(const A& hit,const A& twice,int j){
  uint32_t a=hit[j],b=hit[j+1];
  if((a|b)!=M)return 0;
  int r=0;
  if((b|twice[j])!=M)r|=1;
  if((a|twice[j+1])!=M)r|=2;
  return r?r:4;
}
void rec(size_t i,A hit,A twice){
 if(i==G.size()){counts[type(hit,twice,0)][type(hit,twice,2)]++;return;}
 for(const auto& row:G[i]){A h,d;for(int k=0;k<4;++k){h[k]=hit[k]|row[k];d[k]=twice[k]|(hit[k]&row[k]);}rec(i+1,h,d);}
}
int main(){int n;cin>>n;while(n--){int q,b,c,l;cin>>q>>b>>c>>l;G.resize(l);M=(uint32_t(1)<<q)-1;for(auto&g:G){int k;cin>>k;g.resize(k);for(auto&r:g)for(auto&x:r)cin>>x;}for(auto&r:counts)for(auto&x:r)x=0;rec(0,A{},A{});cout<<q<<' '<<b<<' '<<c;for(auto&r:counts)for(auto x:r)cout<<' '<<x;cout<<'\n';}}
