#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <vector>
using namespace std;
using I=__int128_t; using U=uint64_t;
long long egcd(long long a,long long b,long long& x,long long& y){if(!b){x=1;y=0;return a;}long long s,t,g=egcd(b,a%b,s,t);x=t;y=s-(a/b)*t;return g;}
int main(int argc,char**argv){
 int K=argc>1?stoi(argv[1]):1000000;assert(K>=7&&K<=10000000);
 vector<int> spf(K+1);for(int p=2;p<=K;++p)if(!spf[p])for(int q=p;q<=K;q+=p)if(!spf[q])spf[q]=p;
 U tested=0, congruent=0, roots=0;
 for(U k=7;k<=(U)K;++k){
  vector<U> ws{0};U M=1,v=k;
  while(v>1){U p=spf[v],q=1;while(v%p==0){v/=p;q*=p;}long long x,y;assert(egcd(M,q,x,y)==1);long long inv=(x%(long long)q+q)%q;
   vector<U> ns;for(U w:ws)for(int r=0;r<2;++r){long long delta=((long long)r-(long long)(w%q)+(long long)q)%(long long)q;U z=w+M*((I(delta)*inv)%q);ns.push_back(z);}ws.swap(ns);M*=q;
  }
  assert(M==k);
  U C=k*(k-1),h=(k-1)*(k-1);
  for(U w:ws){assert(w<k&&I(w)*(w-1)%k==0);if(w<=1)continue;++tested;
   I A=I(C)*(h-w),B=I(C)*(2*h-k)-I(2*C-k)*w,D=I(C)*(k-1-w)+I(w)*w;
   assert(D>0&&B>A&&A>0);I n=B/D+1;
   if(n<k+1||n%k!=w-1||I(w)*n%C)continue;++congruent;
   if(A%n==0&&D*n==B+A/n){++roots;cout<<"ROOT k="<<k<<" w="<<w<<endl;}
  }
  if(k==100000||k==1000000||k==(U)K)cout<<"k="<<k<<" nontrivial_idempotents="<<tested<<" congruent="<<congruent<<" roots="<<roots<<endl;
 }
 return roots?1:0;
}
