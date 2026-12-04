#include <algorithm>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <map>
#include <numeric>
#include <stdexcept>
#include <vector>
#include <omp.h>
using U=uint64_t; using W=__uint128_t;
U root(U n){U r=std::sqrt((long double)n);while((W)(r+1)*(r+1)<=n)++r;while((W)r*r>n)--r;return r;}
bool sq(U n){U r=root(n);return r*r==n;}
bool sqw(W n){U r=std::sqrt((long double)n);while((W)(r+1)*(r+1)<=n)++r;while((W)r*r>n)--r;return (W)r*r==n;}
U inv(U a,U m){int64_t r=m,n=a%m,t=0,u=1;while(n){auto q=r/n,z=r-q*n;r=n;n=z;z=t-q*u;t=u;u=z;}if(r!=1)throw std::runtime_error("inverse");t%=int64_t(m);return t<0?t+m:t;}
struct Factors{U d,s;};
struct Prep{
 int X,B;std::vector<int> primes,spf;std::vector<Factors> a;std::vector<std::vector<U>> rr;
 Prep(int X,int B):X(X),B(B),spf(std::max<U>(X+2,root((U)B*X+1)+2)),a(X+1),rr(X+1){
  for(int i=2;i<(int)spf.size();i++){if(!spf[i]){spf[i]=i;primes.push_back(i);}for(int p:primes){if(p>spf[i]||(U)i*p>=spf.size())break;spf[i*p]=p;}}
  for(int x=1;x<=X;x++){a[x]=factor(x+1);if(x==1)continue;int n=x;U m=1;rr[x]={0};while(n>1){int p=spf[n];U pp=1;do{n/=p;pp*=p;}while(n%p==0);std::vector<U> r=p!=2?std::vector<U>{1,pp-1}:pp==2?std::vector<U>{1}:pp==4?std::vector<U>{1,3}:std::vector<U>{1,pp-1,1+pp/2,pp/2-1};U im=inv(m,pp);std::vector<U> next;for(U z:rr[x])for(U w:r)next.push_back(z+m*((w+pp-z%pp)%pp*im%pp));rr[x].swap(next);m*=pp;}std::sort(rr[x].begin(),rr[x].end());assert(std::adjacent_find(rr[x].begin(),rr[x].end())==rr[x].end());for(U z:rr[x])assert(z*z%x==1);}
 }
 Factors factor(U n)const{U d=n,s=1;for(U p:primes){U pp=p*p;if(pp>d)break;while(d%pp==0){d/=pp;s*=p;}}return {d,s};}
};
struct Row{int b;U models=0,generated=0,matches=0,excluded1=0,best=0;std::map<U,std::vector<int>> rich;};
Row search(const Prep&p,int b,U cap,bool all=false){
 Row r;r.b=b;auto f0=p.factor(3*(2*(U)b+1));U tmax=root((2*cap+1)/f0.d);std::vector<std::vector<int>> marks(tmax+1);
 for(U t=1;t<=tmax;t+=2){U c=(f0.d*t*t-1)/2;if(c<=(U)b)continue;if(sqw((W)2*(b+1)*(c+1))){r.excluded1++;continue;}marks[t].push_back(2);r.models++;}
 std::vector<U> sf(p.X+1),s(p.X+1,1);for(int x=1;x<=p.X;x++)sf[x]=(U)b*x+1;
 for(U q:p.primes){U pp=q*q;if(pp>(U)b*p.X+1)break;if(b%q==0)continue;U first=pp-inv(b,pp);for(U x=first;x<=(U)p.X;x+=pp){while(sf[x]%pp==0){sf[x]/=pp;s[x]*=q;}}}
 for(U x=3;x<=(U)p.X;x++){U g=std::gcd(p.a[x].d,sf[x]),d=p.a[x].d/g*(sf[x]/g),h=p.a[x].s*s[x]*g;assert((W)d*h*h==(W)(x+1)*(b*x+1));U lo=root(((U)b*x+1)/d)+1,hi=root((cap*x+1)/d);if(lo>hi)continue;
 for(U z:p.rr[x]){U k=(h%x)*z%x;if(k<lo)k+=((lo-k+x-1)/x)*x;for(;k<=hi;k+=x){r.generated++;U v=d*k*k;assert(v%x==1);U c=(v-1)/x;assert(c>(U)b&&c<=cap);U v0=2*c+1;if(v0%f0.d)continue;U q=v0/f0.d,t=root(q);if(t*t!=q)continue;assert(t<=tmax&&t%2);if(marks[t].empty())continue;r.matches++;marks[t].push_back(x);}}}
 for(U t=1;t<=tmax;t+=2){auto &v=marks[t];r.best=std::max<U>(r.best,v.size());if(v.size()>=(all?1:3)){U c=(f0.d*t*t-1)/2;assert(std::adjacent_find(v.begin(),v.end())==v.end());for(U x:v)assert(sqw((W)(x+1)*(b*x+1)*(c*x+1)));r.rich.emplace(c,std::move(v));}}
 return r;
}
void selftest(){Prep p(300,30);U models=0;for(int b=2;b<=30;b++){auto r=search(p,b,3000,true);std::map<U,std::vector<int>> exact;for(U c=b+1;c<=3000;c++){if(sqw((W)2*(b+1)*(c+1))||!sqw((W)3*(2*b+1)*(2*c+1)))continue;std::vector<int> v;for(U x=2;x<=300;x++)if(sqw((W)(x+1)*(b*x+1)*(c*x+1)))v.push_back(x);exact[c]=v;}assert(exact==r.rich&&r.models==exact.size());models+=exact.size();}std::cerr<<"brute controls="<<models<<"\n";}
int main(int argc,char**argv){selftest();if(argc!=6)return 2;int X=std::stoi(argv[1]),lo=std::stoi(argv[2]),hi=std::stoi(argv[3]),threads=std::stoi(argv[5]);U cap=std::stoull(argv[4]);assert(X>=3&&X<=1000000&&lo>=2&&hi>=lo&&hi<=10000&&cap<=1000000000000ULL);Prep p(X,hi);omp_set_num_threads(threads);
 #pragma omp parallel for schedule(dynamic,1)
 for(int b=lo;b<=hi;b++){auto r=search(p,b,cap);std::string line="{\"b\":"+std::to_string(b)+",\"models\":"+std::to_string(r.models)+",\"excluded1\":"+std::to_string(r.excluded1)+",\"generated\":"+std::to_string(r.generated)+",\"matches\":"+std::to_string(r.matches)+",\"best\":"+std::to_string(r.best)+",\"rich\":[";bool first=true;for(auto &[c,v]:r.rich){if(!first)line+=",";first=false;line+="{\"c\":"+std::to_string(c)+",\"x\":[";for(size_t i=0;i<v.size();i++){if(i)line+=",";line+=std::to_string(v[i]);}line+="]}";}line+="]}";
 #pragma omp critical
 {std::cout<<line<<"\n"<<std::flush;}}
}
