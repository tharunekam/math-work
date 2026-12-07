#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <string>
#include <tuple>
#include <vector>

using U = std::uint64_t;
using W = unsigned __int128;
struct Pair { unsigned i,j; U shift; };
struct Win { unsigned i,j; U p; };
std::vector<unsigned> primes;
U trial_divisions=0, compositeness_tests=0, positive_occurrences=0;

U power(U a,U n,U m) {
    U z=1;
    while(n) {
        if(n&1) z=static_cast<U>(static_cast<W>(z)*a%m);
        n/=2;
        if(n) a=static_cast<U>(static_cast<W>(a)*a%m);
    }
    return z;
}

bool fails_strong_test(U p,U a) {
    U d=p-1;
    unsigned s=0;
    while(!(d&1)) {++s;d/=2;}
    U v=power(a,d,p);
    if(v==1 || v==p-1) return false;
    for(unsigned j=1;j<s;++j) {
        v=static_cast<U>(static_cast<W>(v)*v%p);
        if(v==p-1) return false;
    }
    return true;
}

unsigned proper_factor(U n) {
    for(auto q:primes) {
        if(static_cast<U>(q)*q>n) break;
        if(n%q==0) return q;
    }
    return 0;
}

bool proved_prime(U n) {
    assert(n>=3 && (n&1));
    if(n>37) {
        for(U q:{3,5,7,11,13,17,19,23,29,31,37}) if(n%q==0) return false;
        for(U b:{2,3,5,7}) {
            ++compositeness_tests;
            if(fails_strong_test(n,b)) return false;
        }
    }
    // All candidates surviving the negative tests undergo the complete prime-divisor test.
    for(auto q:primes) {
        if(static_cast<U>(q)*q>n) break;
        ++trial_divisions;
        if(n%q==0) return false;
    }
    ++positive_occurrences;
    return true;
}

int main(int argc,char** argv) {
    assert(argc==2);
    const std::string prefix=argv[1];
    constexpr unsigned limit=2000000;
    std::vector<bool> c(limit+1);
    for(unsigned p=2;p<=limit;++p) if(!c[p]) {
        primes.push_back(p);
        if(static_cast<U>(p)*p<=limit) for(unsigned j=p*p;j<=limit;j+=p)c[j]=true;
    }
    std::array<U,64> f={0,1};
    for(unsigned i=2;i<64;++i)f[i]=f[i-1]+f[i-2];
    std::map<unsigned,std::vector<Pair>> menu;
    for(unsigned i=2;i<64;++i) {
        if(f[i]>static_cast<U>(limit)*limit || !(f[i]&1))continue;
        for(unsigned j=2;j<64;++j) {
            if(f[j]>limit || !(f[j]&1))continue;
            U s=f[i]+f[j]*f[j];
            if(s+3<=static_cast<U>(limit)*limit+2)menu[std::min(i,j)].push_back({i,j,s});
        }
    }
    std::ofstream ex(prefix+"-exceptions.tsv"), indices(prefix+"-indices.txt"), values(prefix+"-values.txt");
    assert(ex&&indices&&values);
    const std::string alp="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
    U roots=0, ordinary_only=0, squared_only=0, both=0, neither=0, ordinary_hits=0, squared_hits=0;
    std::map<unsigned,U> height_count;
    for(auto m:primes) {
        if(m<23)continue;
        ++roots;
        const U n=static_cast<U>(m)*m+2;
        unsigned h=0;
        std::vector<Win> wins;
        for(const auto& q:menu) {
            for(const auto& a:q.second) {
                if(a.shift+3>n)continue;
                U p=n-a.shift;
                if(proved_prime(p))wins.push_back({a.i,a.j,p});
            }
            if(!wins.empty()){h=q.first;break;}
        }
        assert(h); ++height_count[h];
        const auto best=*std::min_element(wins.begin(),wins.end(),[](const auto& a,const auto& b){
            if(a.p!=b.p)return a.p>b.p;
            return std::tie(a.i,a.j)<std::tie(b.i,b.j);
        });
        indices<<alp[best.i]<<alp[best.j];
        bool l=false,r=false;
        for(const auto& w:wins) {
            l|=w.i==2; r|=w.j==2;
            ordinary_hits+=w.i==2; squared_hits+=w.j==2;
            values<<w.p<<'\n';
        }
        if(l&&r)++both;else if(l)++ordinary_only;else if(r)++squared_only;else ++neither;
        if(h>2) {
            ex<<"H "<<m<<' '<<h<<'\n';
            for(const auto& w:wins)ex<<"W "<<m<<' '<<w.i<<' '<<w.j<<' '<<w.p<<'\n';
            for(const auto& [k, opts]:menu) {
                if(k>=h)break;
                for(const auto& a:opts)if(a.shift+3<=n) {
                    const U p=n-a.shift,d=proper_factor(p);
                    assert(d>1&&d<p&&p%d==0);
                    ex<<"D "<<m<<' '<<a.i<<' '<<a.j<<' '<<p<<' '<<d<<'\n';
                }
            }
        }
        if(h>=5)for(const auto& [k,opts]:menu) {
            if(k<h)continue;
            for(const auto& a:opts)if(a.shift+3<=n && proved_prime(n-a.shift)) {
                ex<<"A "<<m<<' '<<a.i<<' '<<a.j<<' '<<n-a.shift<<'\n';
                values<<n-a.shift<<'\n';
            }
        }
    }
    std::cout<<"roots "<<roots<<"\n";
    for(const auto& [h,n]:height_count)std::cout<<"height "<<h<<' '<<n<<'\n';
    std::cout<<"unit-coverage "<<ordinary_only<<' '<<squared_only<<' '<<both<<' '<<neither<<"\n"
             <<"unit-hits "<<ordinary_hits<<' '<<squared_hits<<"\n"
             <<"positive-literal-occurrences "<<positive_occurrences<<"\n"
             <<"strong-compositeness-tests "<<compositeness_tests<<"\n"
             <<"exhaustive-prime-divisions "<<trial_divisions<<"\n";
}
