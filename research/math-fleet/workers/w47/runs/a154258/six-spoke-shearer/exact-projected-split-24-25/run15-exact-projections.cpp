// Exact maxima of all nonempty free-coordinate projections. Two enumerators:
// default sorts full residue fibers once; 'group' sorts each fixed t-index class separately.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std; using u64=uint64_t; using u128=__uint128_t;
using Max=array<unsigned,3>;
pair<u64,u64> fib(u64 n,u64 p){if(!n)return {0,1};auto [a,b]=fib(n/2,p);u64 c=(u128)a*((2*b+p-a)%p)%p,d=((u128)a*a+(u128)b*b)%p;return n%2?make_pair(d,(c+d)%p):make_pair(c,d);}
void radix(vector<u64>&v,u64 upper){vector<u64>w(v.size());for(int shift=0;(upper>>shift)>0;shift+=11){array<size_t,2048> c{};for(u64 x:v)++c[(x>>shift)&2047];size_t t=0;for(auto&n:c){size_t k=n;n=t;t+=k;}for(u64 x:v)w[c[(x>>shift)&2047]++]=x;v.swap(w);}}
int main(int argc,char**argv){bool group=argc>1;int a,b,c,m;u64 p;while(cin>>a>>b>>c>>m>>p){int D=a*b*c;assert(p<(1ULL<<45));vector<u64> f(6*D+2);f[1]=1;for(int i=2;i<(int)f.size();++i)f[i]=(f[i-1]+f[i-2])%p;if(group)for(int i=0;i<(int)f.size();++i)f[i]=fib(i,p).first;assert(f[6*D]==0&&f[6*D+1]==1);vector<u64>A,B;for(int i=2;i<6*D;i+=6)A.push_back(f[i]);for(int i=4;i<6*D;i+=6)B.push_back(f[i]);int bits=1;while((1ULL<<bits)<(u64)D)++bits;assert(bits+1<19);int q[3]={a,b,c};array<int,8> comp{};for(int s=1;s<8;++s){comp[s]=1;for(int i=0;i<3;++i)if(!(s>>i&1))comp[s]*=q[i];}cout<<a<<' '<<b<<' '<<c<<' '<<m<<' '<<p;
 for(int j=0;j<6;++j){vector<u64>T;for(int i=j;i<6*D;i+=6)T.push_back((u128)f[i]*f[i]%p);assert((int)T.size()==D);array<Max,8> best{};
 if(!group){vector<u64> v;v.reserve(2ULL*D*D);for(int t=0;t<D;++t)for(int ab=0;ab<2;++ab)for(u64 x:(ab?B:A)){u64 r=x+T[t];if(r>=p)r-=p;v.push_back((r<<(bits+1))|((u64)t<<1)|ab);}radix(v,((p-1)<<(bits+1))|((1ULL<<(bits+1))-1));array<vector<Max>,8>counts;array<vector<u64>,8>stamp;for(int s=1;s<8;++s){counts[s].resize(comp[s]);stamp[s].resize(comp[s],UINT64_MAX);}for(u64 x:v){u64 r=x>>(bits+1),t=(x>>1)&((1ULL<<bits)-1);int ab=x&1;assert(t<(u64)D);for(int s=1;s<8;++s){unsigned g=t%comp[s];if(stamp[s][g]!=r){stamp[s][g]=r;counts[s][g]={};}auto&z=counts[s][g];++z[ab];++z[2];best[s][ab]=max(best[s][ab],z[ab]);best[s][2]=max(best[s][2],z[2]);}}}
 else{for(int s=1;s<8;++s)for(int g=0;g<comp[s];++g){vector<u64>v;v.reserve(2ULL*D*(D/comp[s]));for(int ab=0;ab<2;++ab)for(u64 x:(ab?B:A))for(int t=g;t<D;t+=comp[s])v.push_back((((x+T[t])%p)<<1)|ab);radix(v,(p<<1)|1);u64 last=UINT64_MAX;Max ct{};for(u64 x:v){if((x>>1)!=last){last=x>>1;ct={};}++ct[x&1];++ct[2];best[s][x&1]=max(best[s][x&1],ct[x&1]);best[s][2]=max(best[s][2],ct[2]);}}}
 for(int s=1;s<8;++s)for(unsigned n:best[s])cout<<' '<<n;
 }cout<<endl;}}
