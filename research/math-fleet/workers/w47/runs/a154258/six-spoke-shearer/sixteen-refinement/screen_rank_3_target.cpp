#include <iostream>
#include <vector>
#include <array>
#include <cstdint>
#include <algorithm>
using namespace std; using u64=uint64_t;using u128=__uint128_t;
u64 mul(u64 a,u64 b,u64 p){return (u128)a*b%p;}
pair<u64,u64> fib(u64 n,u64 p){u64 a=0,b=1;for(int i=63-__builtin_clzll(n);i>=0;i--){u64 c=mul(a,(2*b+p-a)%p,p),d=(mul(a,a,p)+mul(b,b,p))%p;if((n>>i)&1){a=d;b=(c+d)%p;}else{a=c;b=d;}}return {a,b};}
u64 luc(u64 n,u64 p){u64 a=2%p,b=1;bool odd=false;for(int i=63-__builtin_clzll(n);i>=0;i--){u64 s=odd?p-1:1;u64 c=(mul(a,a,p)+2*p-2*s)%p,d=(mul(a,b,p)+p-s)%p,e=(mul(b,b,p)+2*s)%p;if((n>>i)&1){a=d;b=e;odd=true;}else{a=c;b=d;odd=false;}}return a;}
int main(int argc,char**argv){int J=argc>1?atoi(argv[1]):2000000;bool independent=argc>2;int V[]={7,11,13,17,19,23,29,31};vector<int> ps;for(int x=2;x<=997;x++){bool ok=true;for(int p:ps)if(x%p==0){ok=false;break;}if(ok)ps.push_back(x);}for(int mask=1;mask<256;mask++){int size=__builtin_popcount((unsigned)mask);if(size!=3||(mask&237)!=mask)continue;u64 D=1,phi=1;for(int i=0;i<8;i++)if(mask>>i&1){D*=V[i];phi*=V[i]-1;}
for(int m:{1,3}){u64 h=2*m*D,n=m*D;vector<char> eligible(J+1,1);for(int p:ps){if(h%p==0||p==5)continue;int j=1;while((h*j+1)%p)j++;for(int k=j;k<=J;k+=p)if(h*k+1!=(u64)p)eligible[k]=0;}
int tested=0;vector<u64> hits;for(int j=1;j<=J;j++){u64 p=h*j+1;if(!eligible[j]||(p%5!=1&&p%5!=4))continue;tested++;bool hit;if(independent){hit=luc(n,p)==0;}else{auto [a,b]=fib(n,p);hit=(2*b+p-a)%p==0;}if(hit)hits.push_back(p);}
u64 B=(7*phi*(m==1?1:2)+10*(1<<size)*(m==1?1:2))/10;u64 bit=63-__builtin_clzll(h*(J+1)+1);u64 cap=hits.size()+B/bit;
cout<<mask<<' '<<m<<' '<<J<<' '<<tested<<' '<<B<<' '<<bit<<' '<<cap<<' '<<hits.size();for(auto p:hits)cout<<' '<<p;cout<<'\n';}}
}
