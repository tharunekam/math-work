// Independent group-indexed exact residue hash counts; no radix sorting or packed t-index fibers.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;using u64=uint64_t;using u128=__uint128_t;using M=array<unsigned,3>;
pair<u64,u64> fib(u64 n,u64 p){if(!n)return {0,1};auto [a,b]=fib(n/2,p);u64 c=(u128)a*((2*b+p-a)%p)%p,d=((u128)a*a+(u128)b*b)%p;return n%2?make_pair(d,(c+d)%p):make_pair(c,d);}
int main(){int a,b,c,m;u64 p;while(cin>>a>>b>>c>>m>>p){int D=a*b*c;vector<u64>A,B;for(int i=2;i<6*D;i+=6)A.push_back(fib(i,p).first);for(int i=4;i<6*D;i+=6)B.push_back(fib(i,p).first);assert(fib(2*m*D,p)==make_pair(u64(0),u64(1)));int q[]={a,b,c};array<array<M,8>,6> all{};cout<<a<<' '<<b<<' '<<c<<' '<<m<<' '<<p;
for(int j=0;j<6;++j){if(m==1&&j>=2){all[j]=all[j%2];continue;}vector<u64>T;for(int i=j;i<6*D;i+=6){u64 v=fib(i,p).first;T.push_back((u128)v*v%p);}for(int s=1;s<8;++s){int comp=1;for(int i=0;i<3;++i)if(!(s>>i&1))comp*=q[i];u64 cap=1;while(cap<4ULL*D*(D/comp))cap*=2;bool direct=p<=cap;if(direct)cap=p;vector<u64>keys(cap,UINT64_MAX);vector<unsigned> ca(cap),cb(cap);vector<size_t> touched;touched.reserve(min<u64>(p,2ULL*D*(D/comp)));auto &best=all[j][s];for(int g=0;g<comp;++g){for(int ab=0;ab<2;++ab){for(int t=g;t<D;t+=comp){u64 y=T[t];for(u64 x:(ab?B:A)){u64 z=x+y;if(z>=p)z-=p;size_t h=direct?z:(z*11400714819323198485ULL)>>(64-__builtin_ctzll(cap));while(keys[h]!=z&&keys[h]!=UINT64_MAX)h=(h+1)&(cap-1);if(keys[h]!=z){keys[h]=z;ca[h]=cb[h]=0;touched.push_back(h);}unsigned v=ab?++cb[h]:++ca[h];best[ab]=max(best[ab],v);best[2]=max(best[2],ca[h]+cb[h]);}}}for(size_t h:touched)keys[h]=UINT64_MAX;touched.clear();}}}
for(auto row:all)for(int s=1;s<8;++s)for(auto v:row[s])cout<<' '<<v;cout<<endl;}}
