#include <boost/multiprecision/cpp_int.hpp>
#include <cassert>
#include <algorithm>
#include <fstream>
#include <string>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <set>
#include <vector>
using namespace std; using U=boost::multiprecision::uint256_t;
string decimal(U x){string s;do{s+=char(48+static_cast<unsigned>(x%10));x/=10;}while(x);reverse(s.begin(),s.end());return s;}
pair<int,int> fib(int n,int p){if(!n)return {0,1};auto [a,b]=fib(n/2,p);int c=1LL*a*((2LL*b-a+p)%p)%p,d=(1LL*a*a+1LL*b*b)%p;return n%2?make_pair(d,(c+d)%p):make_pair(c,d);}
struct Test {int p,r; vector<int>f,sq;};
Test read_test(int T,set<int>& seen){int p,r;cin>>p>>r;assert(p>2&&r>=0&&r<p&&seen.insert(p).second);for(int d=2;1LL*d*d<=p;d++)assert(p%d);Test t{p,r,vector<int>(T),vector<int>(T)};int a=0,b=1;for(int j=0;j<T;j++){t.f[j]=a;t.sq[j]=1LL*a*a%p;int c=(a+b)%p;a=b;b=c;}assert(a==0&&b==1);return t;}
bool good(const vector<Test>&ts,int a,int b){for(const auto&t:ts){int z=t.f[a]+t.sq[b];if(z==t.r||z==t.r+t.p)return false;}return true;}
int main(int argc,char**argv){assert(argc==2);ifstream ext(argv[1]);int L,K,p,G,N;cin>>L>>K>>p>>G>>N;assert(L%3==0);set<int>seen;vector<Test>base;for(int k=0;k<K;k++)base.push_back(read_test(L,seen));vector<int> X,Y;for(int a=0;a<L;a++)for(int b=0;b<L;b++){bool A=a%3,B=b%3;if(p?(A&&B):(A!=B)){if(good(base,a,b)){X.push_back(a);Y.push_back(b);}}}assert(X.size()==size_t(N));vector<U>weight(N,1);int M=1;uint64_t liftchecks=0;for(int g=0;g<G;g++){int m,J;cin>>m>>J;assert(m>1&&gcd(m,M)==1);M*=m;vector<Test>tests;for(int j=0;j<J;j++)tests.push_back(read_test(L*m,seen));U sum=0;for(int k=0;k<N;k++){int c=0;for(int a=X[k];a<L*m;a+=L)for(int b=Y[k];b<L*m;b+=L){c+=good(tests,a,b);++liftchecks;}weight[k]*=c;sum+=weight[k];}cout<<"group "<<m<<" count "<<decimal(sum)<<endl;}uint64_t expected;cin>>expected;U actual=accumulate(weight.begin(),weight.end(),U(0));assert(actual==expected);cout<<"OLD PASS "<<p<<" primes "<<seen.size()<<" base "<<N<<" local pairs "<<liftchecks<<" survivors "<<decimal(actual)<<endl;
int H;ext>>H;U prod=M; uint64_t visits=0;for(int g=0;g<H;g++){int m,d,J;ext>>m>>d>>J;assert(m>1&&d>0&&L%d==0&&gcd(m,L)==1&&gcd(m,static_cast<int>(prod%m))==1);prod*=m;int T=d*m;vector<Test> ts;for(int j=0;j<J;j++){int q,r;ext>>q>>r;assert(q>2&&r>=0&&r<q&&seen.insert(q).second);for(int k=2;1LL*k*k<=q;k++)assert(q%k);assert(fib(T,q)==make_pair(0,1));Test t{q,r,vector<int>(T),vector<int>(T)};for(int k=0;k<T;k++){t.f[k]=fib(k,q).first;t.sq[k]=1LL*t.f[k]*t.f[k]%q;}ts.push_back(move(t));}
// Enumerate the actual local period square in ascending coordinate order, not compressed lift order. Count each eligible base projection independently.
vector<int> c(d*d);for(int a=0;a<T;a++)for(int b=0;b<T;b++){++visits;if(good(ts,a,b))++c[(a%d)*d+b%d];}
// Aggregate over base survivors separately from the generator's weighted greedy histogram.
actual=0;for(int k=0;k<N;k++){weight[k]*=c[(X[k]%d)*d+Y[k]%d];actual+=weight[k];}string want;ext>>want;assert(decimal(actual)==want);cout<<"NEW PASS "<<m<<" period "<<T<<" total local visits "<<visits<<" survivors "<<decimal(actual)<<endl;}
assert(seen.size()==277);U P=U(L)*prod;cout<<"PASS "<<p<<" primes "<<seen.size()<<" period "<<decimal(P)<<" eligible "<<decimal(U(4)*P*P/9)<<" survivors "<<decimal(actual)<<" new local visits "<<visits<<endl;string tail;assert(!(ext>>tail));}
