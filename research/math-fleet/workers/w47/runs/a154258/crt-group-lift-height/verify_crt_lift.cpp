#include <cassert>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <set>
#include <vector>
using namespace std;
struct Test {int p,r; vector<int>f,sq;};
Test read_test(int T,set<int>& seen){int p,r;cin>>p>>r;assert(p>2&&r>=0&&r<p&&seen.insert(p).second);for(int d=2;1LL*d*d<=p;d++)assert(p%d);Test t{p,r,vector<int>(T),vector<int>(T)};int a=0,b=1;for(int j=0;j<T;j++){t.f[j]=a;t.sq[j]=1LL*a*a%p;int c=(a+b)%p;a=b;b=c;}assert(a==0&&b==1);return t;}
bool good(const vector<Test>&ts,int a,int b){for(const auto&t:ts){int z=t.f[a]+t.sq[b];if(z==t.r||z==t.r+t.p)return false;}return true;}
int main(){int L,K,p,G,N;cin>>L>>K>>p>>G>>N;assert(L%3==0);set<int>seen;vector<Test>base;for(int k=0;k<K;k++)base.push_back(read_test(L,seen));vector<int> X,Y;for(int a=0;a<L;a++)for(int b=0;b<L;b++){bool A=a%3,B=b%3;if(p?(A&&B):(A!=B)){if(good(base,a,b)){X.push_back(a);Y.push_back(b);}}}assert(X.size()==size_t(N));vector<uint64_t>weight(N,1);int M=1;uint64_t liftchecks=0;for(int g=0;g<G;g++){int m,J;cin>>m>>J;assert(m>1&&gcd(m,M)==1);M*=m;vector<Test>tests;for(int j=0;j<J;j++)tests.push_back(read_test(L*m,seen));uint64_t sum=0;for(int k=0;k<N;k++){int c=0;for(int a=X[k];a<L*m;a+=L)for(int b=Y[k];b<L*m;b+=L){c+=good(tests,a,b);++liftchecks;}weight[k]*=c;sum+=weight[k];}cout<<"group "<<m<<" count "<<sum<<endl;}uint64_t expected;cin>>expected;uint64_t actual=accumulate(weight.begin(),weight.end(),uint64_t(0));assert(actual==expected);cout<<"PASS "<<p<<" primes "<<seen.size()<<" base "<<N<<" local lift pairs "<<liftchecks<<" total "<<4ULL*L*M*L*M/9<<" survivors "<<actual<<endl;}
