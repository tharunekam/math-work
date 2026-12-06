#include <algorithm>
#include <array>
#include <cassert>
#include <boost/multiprecision/cpp_int.hpp>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <thread>
#include <vector>
using U=uint64_t;using Big=boost::multiprecision::cpp_int;
constexpr U lower=50004294967297ULL, count=536870912ULL, upper=lower+count-1, cutoff=1ULL<<23, base=lower-cutoff, block=1ULL<<24;
// Independent exact summand construction: fast doubling Fibonacci, binomial Catalan.
static std::pair<Big,Big> fib(unsigned n){if(!n)return {0,1};auto [a,b]=fib(n/2);Big c=a*(2*b-a),d=a*a+b*b;if(n%2)return {d,c+d};return {c,d};}
static Big catalan(unsigned t){Big v=1;for(unsigned i=1;i<=t;++i){v*=t+i;assert(v%i==0);v/=i;}assert(v%(t+1)==0);return v/(t+1);}
static bool isprime(U n){
    if(n<3||n%2==0)return false;
    for(U q:{3,5,7,11,13,17,19,23,29,31,37})if(n%q==0)return n==q;
    // Direct 128-bit modular arithmetic, independent bases: first twelve prime bases.
    // Deterministic on this interval (<318665857834031151167461).
    auto prod=[&](U a,U b){return (U)((__uint128_t)a*b%n);};
    U odd=n-1;unsigned twos=0;while(odd%2==0){odd/=2;++twos;}
    for(U q:{2,3,5,7,11,13,17,19,23,29,31,37}){U v=1;for(int bit=63-__builtin_clzll(odd);bit>=0;--bit){v=prod(v,v);if((odd>>bit)&1)v=prod(v,q);}
        if(v==1||v==n-1)continue;
        bool pass=false;for(unsigned j=1;j<twos;++j){v=prod(v,v);if(v==n-1){pass=true;break;}}if(!pass)return false;
    }return true;
}
int main(){
    std::vector<U> F,C;for(unsigned s=2;;++s){Big f=fib(s).first;if(f>upper-3)break;F.push_back(f.convert_to<U>());}
    for(unsigned t=1;;++t){Big c=catalan(t);if(c>upper-3)break;C.push_back(c.convert_to<U>());}
    std::vector<U> sums[2];for(U f:F)for(U c:C)if(f+c<=upper-3)sums[(f+c)%2].push_back(f+c);
    for(auto& v:sums){std::sort(v.begin(),v.end());v.erase(std::unique(v.begin(),v.end()),v.end());}
    unsigned root=1;while(U(root+1)*(root+1)<=upper)++root;
    // Linear base sieve, instead of the first implementation's Eratosthenes sieve.
    std::vector<unsigned> least(root+1),primes;for(unsigned i=2;i<=root;++i){if(!least[i]){least[i]=i;primes.push_back(i);}for(unsigned p:primes){if(p>least[i]||U(p)*i>root)break;least[p*i]=p;}}
    U tableSize=(upper-base)/2+1;std::vector<unsigned char> table(tableSize,1);
    auto sieve=[&](unsigned t){U a=tableSize*t/4,b=tableSize*(t+1)/4;U from=base+2*a;for(unsigned p:primes){if(p==2)continue;U r=from%p;U first=from+(r?p-r:0);if(first%2==0)first+=p;for(U i=(first-base)/2;i<b;i+=p)table[i]=0;}};
    std::vector<std::thread> th;for(unsigned t=0;t<4;++t)th.emplace_back(sieve,t);for(auto& t:th)t.join();th.clear();
    U fast[2];for(int e=0;e<2;++e)fast[e]=std::upper_bound(sums[e].begin(),sums[e].end(),cutoff)-sums[e].begin();
    std::cout<<"f="<<F.size()<<" c="<<C.size()<<" shifts="<<sums[0].size()+sums[1].size()<<'\n';
    std::cout<<"lo="<<lower<<" hi="<<upper<<" N="<<count<<" window="<<cutoff<<" base_primes="<<primes.size()-1<<" fast_odd="<<fast[0]<<" fast_even="<<fast[1]<<'\n';
    struct Result{U fallback=0,success=0,zero=0;};std::array<Result,count/block> R{};
    // Direct per-target lookup rather than bitmap union, in 32 disjoint target blocks.
    auto verify=[&](unsigned tid){std::ofstream evidence("independent-fallback-"+std::to_string(tid)+".tsv");for(U k=tid;k<R.size();k+=4){auto& r=R[k];for(U n=lower+k*block;n<lower+(k+1)*block;++n){unsigned e=1-(n%2);const auto& s=sums[e];U idx=0;bool ok=false;
        for(;idx<fast[e];++idx){U p=n-s[idx];assert(p>=base&&p%2==1);if(table[(p-base)/2]){ok=true;break;}}
        if(ok)continue;
        ++r.fallback;
        for(idx=fast[e];idx<s.size()&&s[idx]<=n-3;++idx)if(isprime(n-s[idx])){ok=true;++r.success;evidence<<n<<'\t'<<s[idx]<<'\t'<<n-s[idx]<<'\n';break;}
        if(!ok){++r.zero;evidence<<n<<"\tZERO\n";}
    }}evidence.close();assert(evidence.good());};
    for(unsigned t=0;t<4;++t)th.emplace_back(verify,t);
    for(auto& t:th)t.join();
    U represented=0,miss=0,zero=0;for(U k=0;k<R.size();++k){auto r=R[k];assert(r.success+r.zero==r.fallback);represented+=block-r.zero;miss+=r.fallback;zero+=r.zero;std::cout<<k<<'\t'<<lower+k*block<<'\t'<<lower+(k+1)*block-1<<'\t'<<block-r.zero<<'\t'<<r.fallback<<'\t'<<r.success<<'\t'<<r.zero<<'\n';}
    std::cout<<"represented="<<represented<<" fallback="<<miss<<" zeros="<<zero<<'\n';return zero?2:0;
}
