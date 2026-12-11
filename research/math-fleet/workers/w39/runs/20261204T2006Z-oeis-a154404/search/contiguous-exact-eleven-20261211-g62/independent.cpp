// Adapted from generation 45 independent.cpp, blob dd95940e2d6d3e9ce0b9e51f3cd21936b4b3a2af.
#include <algorithm>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <thread>
#include <vector>
#include <boost/multiprecision/cpp_int.hpp>
using U=uint64_t;using B=__uint128_t;using Big=boost::multiprecision::cpp_int;
constexpr U LO=50014262730753ULL,N=1ULL<<20,HI=LO+N-1,W=1ULL<<30,SH=1ULL<<20;constexpr unsigned K=15;
template<class F>void par(F f){std::thread ts[4];for(unsigned t=0;t<4;++t)ts[t]=std::thread(f,t);for(auto&t:ts)t.join();}
std::pair<Big,Big> fib(unsigned n){if(!n)return {0,1};auto[a,b]=fib(n/2);Big c=a*(2*b-a),d=a*a+b*b;return n%2?std::pair<Big,Big>{d,c+d}:std::pair<Big,Big>{c,d};}
Big cat(unsigned t){Big a=1;for(unsigned j=1;j<=t;++j){a*=t+j;assert(a%j==0);a/=j;}assert(a%(t+1)==0);return a/(t+1);}
U powm(U a,U d,U n){U r=1;for(;d;d>>=1,a=B(a)*a%n)if(d&1)r=B(r)*a%n;return r;}
bool filter(U n){if(n<3||n%2==0)return false;for(U q:{3,5,7,11,13,17,19,23,29,31,37})if(n%q==0)return n==q;U d=n-1;unsigned k=0;while(!(d&1)){d>>=1;++k;}for(U q:{2ULL,325ULL,9375ULL,28178ULL,450775ULL,9780504ULL,1795265022ULL}){if(q%n==0)continue;U x=powm(q%n,d,n);if(x==1||x==n-1)continue;bool ok=false;for(unsigned j=1;j<k;++j){x=B(x)*x%n;if(x==n-1){ok=true;break;}}if(!ok)return false;}return true;}
int main(){
 std::vector<U> f,c,h;for(unsigned s=2;;++s){Big a=fib(s).first;if(a>HI-3)break;f.push_back(a.convert_to<U>());}for(unsigned t=1;;++t){Big a=cat(t);if(a>HI-3)break;c.push_back(a.convert_to<U>());}for(U a:f)for(U b:c)if(a+b<=HI-3)h.push_back(a+b);std::sort(h.begin(),h.end());h.erase(std::unique(h.begin(),h.end()),h.end());
 U root=std::sqrt((long double)HI);while((root+1)*(root+1)<=HI)++root;while(root*root>HI)--root;std::vector<unsigned> least(root+1),primes;for(unsigned i=2;i<=root;++i){if(!least[i]){least[i]=i;primes.push_back(i);}for(unsigned q:primes){if(q>least[i]||U(i)*q>root)break;least[i*q]=q;}}
 // The seven consecutive prime bases 2,3,5,7,11,13,17 are deterministic below 341550071728321.
 auto exact=[&](U n){assert(n>=3&&n%2==1&&n<341550071728321ULL);for(U a:{2,3,5,7,11,13,17}){if(n==a)return true;if(n%a==0)return false;}U d=n-1;unsigned k=0;while(!(d&1)){d>>=1;++k;}for(U a:{2,3,5,7,11,13,17}){U x=powm(a,d,n);if(x==1||x==n-1)continue;bool ok=false;for(unsigned j=1;j<k;++j){x=B(x)*x%n;if(x==n-1){ok=true;break;}}if(!ok)return false;}return true;};
 std::vector<U> shifts[2];for(U d:h)shifts[d%2].push_back(d);U fast[2];for(unsigned e=0;e<2;++e)fast[e]=std::upper_bound(shifts[e].begin(),shifts[e].end(),W)-shifts[e].begin();
 std::cout<<"f="<<f.size()<<" c="<<c.size()<<" shifts="<<h.size()<<" lo="<<LO<<" hi="<<HI<<" N="<<N<<" W="<<W<<" base_primes="<<primes.size()<<" fast0="<<fast[0]<<" fast1="<<fast[1]<<'\n';
 U base=LO-W,sz=(N+W)/2;assert(base%2&&base>root&&sz%256==0);std::vector<U>bits(sz/64+1,~0ULL);
 par([&](unsigned t){U a=sz*t/4,b=sz*(t+1)/4,from=base+2*a;for(U q:primes){if(q==2)continue;U m=(from+q-1)/q*q;if(!(m&1))m+=q;for(U j=(m-base)/2;j<b;j+=q)bits[j/64]&=~(1ULL<<(j%64));}});
 auto isfast=[&](U q){assert(q>=base&&q%2);U i=(q-base)/2;assert(i<sz);return (bits[i/64]>>(i%64))&1;};
 std::vector<U>cov[2][K];for(auto&e:cov)for(auto&v:e)v.resize(N/128);
 par([&](unsigned t){for(unsigned e=0;e<2;++e)for(U i=0;i<fast[e];++i){U d=shifts[e][i],st=(LO+e-d-base)/2,q=st/64,r=st%64;assert(base+2*st==LO+e-d);auto&v=cov[e];for(U j=v[0].size()*t/4;j<v[0].size()*(t+1)/4;++j){U x=r?(bits[q+j]>>r)|(bits[q+j+1]<<(64-r)):bits[q+j];for(unsigned a=K-1;a>0;--a)v[a][j]|=v[a-1][j]&x;v[0][j]|=x;}}});
 std::vector<std::pair<U,std::vector<U>>>rec[N/SH];
 par([&](unsigned t){for(U k=t;k<N/SH;k+=4)for(unsigned e=0;e<2;++e)for(U j=k*SH/128;j<(k+1)*SH/128;++j){U m=~cov[e][K-1][j];while(m){unsigned bit=__builtin_ctzll(m);m&=m-1;U n=LO+2*(64*j+bit)+e;std::vector<U>ds;for(U d:shifts[e]){if(d>n-3)break;U p=n-d;if(d<=W?isfast(p):filter(p)){ds.push_back(d);if(ds.size()==K)break;}}rec[k].push_back({n,ds});}}});
 std::ofstream out("independent-fallback.tsv");std::vector<U>audit;U fallback=0,low=0;std::map<U,std::vector<U>> low_ind,low_primary;
 for(U k=0;k<N/SH;++k){std::sort(rec[k].begin(),rec[k].end());U bad=0;for(auto&[n,ds]:rec[k]){assert(n>=LO+k*SH&&n<LO+(k+1)*SH);out<<n<<'\t'<<ds.size();for(U d:ds){out<<'\t'<<d;audit.push_back(n-d);}out<<'\n';if(ds.size()<K){++bad;low_ind.emplace(n,ds);}}fallback+=rec[k].size();low+=bad;std::cout<<k<<'\t'<<LO+k*SH<<'\t'<<LO+(k+1)*SH-1<<'\t'<<rec[k].size()<<'\t'<<bad<<'\n';}out.close();assert(out.good());
 std::ifstream in("primary-fallback.tsv");std::set<U> seen;std::vector<U> primary_counts(N/SH);U n,k,d;while(in>>n>>k){assert(n>=LO&&n<=HI&&seen.insert(n).second&&k<=K);U prev=0;std::vector<U>ds;for(U i=0;i<k;++i){in>>d;assert(in&&d>prev&&std::binary_search(h.begin(),h.end(),d)&&d<=n-3&&(n-d)%2==1);prev=d;ds.push_back(d);audit.push_back(n-d);}if(k<K)low_primary.emplace(n,ds);++primary_counts[(n-LO)/SH];}assert(in.eof());assert(low_primary==low_ind&&low_ind.size()==5);
 U occurrences=audit.size();std::sort(audit.begin(),audit.end());audit.erase(std::unique(audit.begin(),audit.end()),audit.end());par([&](unsigned t){for(U i=t;i<audit.size();i+=4)assert(exact(audit[i]));});
 // Exact full trial division for every eligible indexed pair at all sub-15 targets.
 unsigned min_count=K;U trial_pairs=0,trial_divisions=0;auto trial=[&](U v){if(v<3||v%2==0)return false;for(U q:primes){if(q*q>v)break;++trial_divisions;if(v%q==0)return false;}return true;};
 std::ofstream cert("low-indexed.tsv");for(auto&[target,ds]:low_ind){std::set<U> found;unsigned count=0;for(unsigned i=0;i<f.size();++i)for(unsigned j=0;j<c.size();++j){U shift=f[i]+c[j];if(shift>target-3)continue;++trial_pairs;U p=target-shift;if(trial(p)){found.insert(shift);++count;cert<<target<<'\t'<<i+2<<'\t'<<j+1<<'\t'<<p<<'\n';}}assert(std::vector<U>(found.begin(),found.end())==ds);min_count=std::min(min_count,count);std::cout<<"exact_low="<<target<<" distinct="<<ds.size()<<" indexed="<<count<<'\n';}cert.close();assert(cert.good()&&min_count==11);
 std::cout<<"primary_fallbacks="<<seen.size()<<" primary_shards=";for(U x:primary_counts)std::cout<<x<<',';std::cout<<" deterministic_bounded_mr_occurrences="<<occurrences<<" distinct_residuals="<<audit.size()<<" independent_fallbacks="<<fallback<<" low="<<low<<" fifteen_or_more="<<N-low<<" exact_min_indexed="<<min_count<<" trial_pairs="<<trial_pairs<<" trial_divisions="<<trial_divisions<<'\n';return 0;
}
