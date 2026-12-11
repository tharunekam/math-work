// W39 g56: lower-band neighborhood census derived from g55 neighborhood.cpp (3c295533abd9a6a21f9b82bf3c0c6596dc32921f); seeds are the four g6 exact-six minimizers.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <vector>
#include <boost/multiprecision/cpp_int.hpp>
using U=uint64_t;using B=__uint128_t;using Big=boost::multiprecision::cpp_int;
constexpr U A=20000000000000001ULL,Z=20999999999999999ULL,M=7420738134810ULL;
constexpr unsigned P=1021;const std::vector<U> seeds={7488854309006335ULL,8929377103416265ULL,7670762673554245ULL,8734329295769155ULL};
std::vector<unsigned> primes(bool audit){std::vector<unsigned> ps;if(audit){std::vector<bool>s(P+1,true);s[0]=s[1]=false;for(unsigned p=2;p*p<=P;p++)if(s[p])for(unsigned j=p*p;j<=P;j+=p)s[j]=false;for(unsigned p=2;p<=P;p++)if(s[p])ps.push_back(p);}else for(unsigned p=2;p<=P;p++){bool good=true;for(unsigned q:ps){if(q*q>p)break;if(p%q==0){good=false;break;}}if(good)ps.push_back(p);}return ps;}
std::pair<Big,Big> fib(unsigned n){if(!n)return {0,1};auto[a,b]=fib(n/2);Big c=a*(2*b-a),d=a*a+b*b;return n%2?std::pair<Big,Big>{d,c+d}:std::pair<Big,Big>{c,d};}
std::map<U,unsigned> shifts(bool audit){std::vector<U>f,c; if(audit){for(unsigned s=2;;s++){Big x=fib(s).first;if(x>Z)break;f.push_back(x.convert_to<U>());}for(unsigned t=1;;t++){Big x=1;for(unsigned j=1;j<=t;j++){x*=t+j;assert(x%j==0);x/=j;}assert(x%(t+1)==0);x/=t+1;if(x>Z)break;c.push_back(x.convert_to<U>());}}else{f={1,2};c={1};while(B(f.back())+f[f.size()-2]<=Z)f.push_back(f.back()+f[f.size()-2]);for(U t=1;;t++){B x=B(c.back())*(4*t+2)/(t+2);if(x>Z)break;c.push_back(U(x));}}std::map<U,unsigned> h;for(U x:f)for(U y:c)if(B(x)+y+3<=Z)h[x+y]++;return h;}
U mul(U x,U y,U n){return B(x)*y%n;}
bool prime(U n,bool audit){assert(n>2&&n%2);U d=n-1;unsigned s=0;while(!(d%2)){d/=2;s++;}const std::vector<U> bases=audit?std::vector<U>{2,3,5,7,11,13,17,19,23,29,31,37}:std::vector<U>{2,325,9375,28178,450775,9780504,1795265022};for(U a:bases){a%=n;if(!a)continue;U x=1;if(audit){for(int j=63-__builtin_clzll(d);j>=0;j--){x=mul(x,x,n);if((d>>j)&1)x=mul(x,a,n);}}else{for(U k=d;k;k>>=1,a=mul(a,a,n))if(k&1)x=mul(x,a,n);}if(x==1||x==n-1)continue;bool ok=false;for(unsigned j=1;j<s;j++){x=mul(x,x,n);if(x==n-1){ok=true;break;}}if(!ok)return false;}return true;}
std::vector<U> classes(const std::vector<unsigned>&ps,bool audit){std::vector<unsigned>q;U prod=1;for(unsigned p:ps)if(p<=37){q.push_back(p);prod*=p;}assert(prod==M);std::set<U>r;for(U n:seeds)for(unsigned p:q)for(unsigned j=0;j<p;j++){if(!audit)r.insert((n%M+(M/p)*j)%M);else{U x=0;for(unsigned v:q){U m=M/v,k=1;while((m%v)*k%v!=1)k++;x=(x+U(B(v==p?j:n%v)*m*k%M))%M;}r.insert(x);}}return {r.begin(),r.end()};}
int main(int argc,char**argv){assert(argc==3);bool audit=std::string(argv[1])=="audit";assert(audit||std::string(argv[1])=="primary");unsigned shard=std::stoul(argv[2]);assert(shard<4);auto ps=primes(audit);auto h=shifts(audit);auto cls=classes(ps,audit);std::vector<U>v;for(auto [x,m]:h)v.push_back(x);unsigned H=v.size(),L=(H+63)/64;std::vector<std::vector<std::vector<unsigned>>> buckets;std::vector<std::vector<std::vector<U>>> masks;for(unsigned p:ps){if(audit){std::vector<std::vector<U>> z(p,std::vector<U>(L,~U(0)));for(unsigned i=0;i<H;i++)z[v[i]%p][i/64]&=~(U(1)<<(i%64));masks.push_back(std::move(z));}else{std::vector<std::vector<unsigned>>z(p);for(unsigned i=0;i<H;i++)z[v[i]%p].push_back(i);buckets.push_back(std::move(z));}}
std::ofstream out(std::string(argv[1])+"-"+argv[2]+".tsv");U count=0,tests=0,witnesses=0,triples=0;unsigned minimum=999;std::vector<U>mins;std::map<unsigned,U>hist;
for(unsigned k=cls.size()*shard/4;k<cls.size()*(shard+1)/4;k++){U r=cls[k],n=A+(r+M-A%M)%M;for(;n<=Z;n+=M){unsigned eligible=std::upper_bound(v.begin(),v.end(),n-3)-v.begin();std::vector<U>w;unsigned indexed=0;
if(audit){std::vector<U>z(L,~U(0));for(unsigned j=0;j<ps.size();j++){const auto&m=masks[j][n%ps[j]];for(unsigned i=0;i<L;i++)z[i]&=m[i];}for(unsigned i=0;i<eligible;i++)if((z[i/64]>>(i%64))&1){tests++;if(prime(n-v[i],true))w.push_back(v[i]);}for(unsigned p:ps)if(p!=2&&h.count(n-p))w.push_back(n-p);std::sort(w.begin(),w.end());assert(std::adjacent_find(w.begin(),w.end())==w.end());}
else{std::vector<uint8_t>blocked(eligible);for(unsigned j=0;j<ps.size();j++)for(unsigned i:buckets[j][n%ps[j]])if(i<eligible&&n-v[i]!=ps[j])blocked[i]=1;for(unsigned i=0;i<eligible;i++)if(!blocked[i]){tests++;if(prime(n-v[i],false))w.push_back(v[i]);}}
for(U x:w){indexed+=h.at(x);}out<<n<<'\t'<<w.size()<<'\t'<<indexed;for(U x:w)out<<'\t'<<x;out<<'\n';count++;witnesses+=w.size();triples+=indexed;hist[indexed]++;if(indexed<minimum){minimum=indexed;mins.clear();}if(indexed==minimum)mins.push_back(n);}}
out.close();assert(out.good());std::cout<<"mode="<<argv[1]<<" shard="<<shard<<" classes="<<cls.size()<<" shifts="<<H<<" targets="<<count<<" tests="<<tests<<" witnesses="<<witnesses<<" triples="<<triples<<" min_indexed="<<minimum<<"\nhistogram";for(auto[k,v]:hist)std::cout<<' '<<k<<':'<<v;std::cout<<"\nminimizers";for(U n:mins)std::cout<<' '<<n;std::cout<<'\n';}
