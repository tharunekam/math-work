#include <iostream>
#include <vector>
#include <algorithm>
#include <cstdint>
#include <cassert>
using namespace std; using u64=uint64_t; using u128=__uint128_t;
const unsigned M=1<<22;
pair<u64,u64> fib(u64 n,u64 p){if(!n)return {0,1};auto [a,b]=fib(n/2,p);u64 c=(u128)a*((2*b+p-a)%p)%p,d=((u128)a*a+(u128)b*b)%p;return n%2?make_pair(d,(c+d)%p):make_pair(c,d);}
int main(int argc,char**argv){bool check=argc>1;int a,b,c,m;u64 p;while(cin>>a>>b>>c>>m>>p){int D=a*b*c;vector<u64> f(6*D+2);f[1]=1;for(int i=2;i<(int)f.size();++i)f[i]=(f[i-1]+f[i-2])%p;if(check)for(int i=0;i<(int)f.size();++i){auto v=fib(i,p);assert(v.first==f[i]);f[i]=v.first;}
 vector<u64>A,B;for(int i=2;i<6*D;i+=6)A.push_back(f[i]);for(int i=4;i<6*D;i+=6)B.push_back(f[i]);assert(A.size()==D&&B.size()==D);cout<<a<<' '<<b<<' '<<c<<' '<<m<<' '<<p;
 vector<unsigned> X(M),Y(M);for(int j=0;j<6;j++){fill(X.begin(),X.end(),0);fill(Y.begin(),Y.end(),0);vector<u64>T;for(int i=j;i<6*D;i+=6)T.push_back((u128)f[i]*f[i]%p);assert(T.size()==D);
 if(!check){for(u64 t:T){for(u64 x:A){u64 r=x+t;if(r>=p)r-=p;++X[r&(M-1)];}for(u64 x:B){u64 r=x+t;if(r>=p)r-=p;++Y[r&(M-1)];}}}
 else{for(u64 x:A)for(u64 t:T)++X[((x+t)%p)%M];for(u64 x:B)for(u64 t:T)++Y[((x+t)%p)%M];}
 unsigned ma=0,mb=0,mc=0;u64 sa=0,sb=0;for(unsigned i=0;i<M;i++){ma=max(ma,X[i]);mb=max(mb,Y[i]);mc=max(mc,X[i]+Y[i]);sa+=X[i];sb+=Y[i];}assert(sa==(u64)D*D&&sb==sa);cout<<' '<<ma<<' '<<mb<<' '<<mc;}
 cout<<endl;}}
