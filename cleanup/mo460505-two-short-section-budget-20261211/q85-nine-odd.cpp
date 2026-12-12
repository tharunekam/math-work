#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;
using M=__uint128_t;
using V=array<int,5>;
int pc(M m){return __builtin_popcountll((uint64_t)m)+__builtin_popcountll((uint64_t)(m>>64));}
int main(){
 vector<V> p; vector<int> basis,extra;
 for(int n=1;n<243;n++){V v{};int a=n;for(auto &x:v){x=a%3;a/=3;}int i=0;while(!v[i])i++;if(v[i]!=1)continue;int k=0;for(int x:v)k+=x!=0;(k==1?basis:extra).push_back(p.size());p.push_back(v);}
 assert(p.size()==121&&basis.size()==5&&extra.size()==116);
 vector<M> z(121);for(int i=0;i<121;i++)for(int j=0;j<121;j++){int s=0;for(int k=0;k<5;k++)s+=p[i][k]*p[j][k];if(s%3==0)z[i]|=M(1)<<j;}
 M base=0;for(int i:basis)base^=z[i];
 long long total=0,size60=0,divisible=0;
 for(int a=0;a<116;a++)for(int b=a+1;b<116;b++)for(int c=b+1;c<116;c++)for(int d=c+1;d<116;d++){
 ++total;M S=base^z[extra[a]]^z[extra[b]]^z[extra[c]]^z[extra[d]];if(pc(S)!=60)continue;++size60;
 bool ok=true;for(int i=0;i<121;i++){if(pc(S&z[i])%3){ok=false;break;}}
 if(ok)++divisible;
 }
 cout<<"total "<<total<<" size60 "<<size60<<" all_hyperplane_counts_divisible_by_3 "<<divisible<<'\n';
 assert(total==7160245&&size60==1888680&&divisible==0);
}
