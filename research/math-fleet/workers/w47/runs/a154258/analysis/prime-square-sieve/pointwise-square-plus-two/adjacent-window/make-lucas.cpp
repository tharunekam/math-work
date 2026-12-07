#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <string>
#include <vector>

using U = std::uint64_t;
using W = unsigned __int128;
constexpr unsigned cap = 2'000'000;
std::vector<unsigned> primes, spf(cap + 1);
struct Certificate { U g; std::vector<U> factors; };
std::map<U, Certificate> nodes;

U power(U a, U n, U m) {
    U r = 1;
    while (n) {
        if (n & 1) r = static_cast<U>(static_cast<W>(r) * a % m);
        n /= 2;
        if (n) a = static_cast<U>(static_cast<W>(a) * a % m);
    }
    return r;
}

// Fast path for prospective factors. Every accepted node is subsequently certified by Lucas.
bool probable_prime(U n) {
    if (n <= cap) return n >= 2 && spf[n] == n;
    if (n % 2 == 0) return false;
    U d=n-1; unsigned e=0;
    while (d % 2 == 0) { d/=2; ++e; }
    for (U a : {2,3,5,7,11,13,17}) {
        U z=power(a,d,n);
        if (z==1 || z==n-1) continue;
        bool neg=false;
        for (unsigned j=1;j<e;++j) {
            z=static_cast<U>(static_cast<W>(z)*z%n);
            if (z==n-1) {neg=true; break;}
        }
        if (!neg) return false;
    }
    return true;
}

std::vector<U> factors(U n) {
    std::vector<U> result;
    if (n>cap && probable_prime(n)) return {n};
    for (const auto q : primes) {
        if (n<=cap) {
            while (n>1) {
                const auto d=spf[n];
                result.push_back(d);
                n/=d;
            }
            break;
        }
        if (static_cast<U>(q)*q>n) { result.push_back(n); n=1; break; }
        if (n%q==0) {
            do {result.push_back(q);n/=q;} while(n%q==0);
            if (n>cap && probable_prime(n)) {result.push_back(n);n=1;break;}
        }
    }
    assert(n==1);
    return result;
}

void certify(U n) {
    if (n<=97) { assert(n>1 && spf[n]==n); return; }
    if (nodes.count(n)) return;
    auto ds=factors(n-1);
    U product=1;
    for (auto q : ds) {
        product*=q;
        certify(q);
    }
    assert(product==n-1);
    for (U g=2;g<n;++g) {
        if (power(g,n-1,n)!=1) continue;
        bool good=true;
        U last=0;
        for (auto q : ds) {
            if (q!=last && power(g,(n-1)/q,n)==1) { good=false; break; }
            last=q;
        }
        if (good) { nodes.emplace(n,Certificate{g,std::move(ds)}); return; }
    }
    assert(false);
}

int main(int argc, char** argv) {
    assert(argc==2);
    for (unsigned i=2;i<=cap;++i) {
        if (spf[i]) continue;
        spf[i]=i; primes.push_back(i);
        if (static_cast<U>(i)*i<=cap) {
            for(unsigned j=i*i;j<=cap;j+=i) if(!spf[j]) spf[j]=i;
        }
    }
    std::ifstream input(argv[1]); assert(input);
    std::string indices, part;
    while(input>>part) indices+=part;
    const std::string abc="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
    std::array<U,64> fib={0,1};
    for(unsigned i=2;i<64;++i) fib[i]=fib[i-1]+fib[i-2];
    std::size_t rank=0;
    for(auto m : primes) {
        if(m<23) continue;
        const auto i=abc.find(indices.at(2*rank)), j=abc.find(indices.at(2*rank+1));
        assert(i<64 && j<64 && (fib[i]&1) && (fib[j]&1));
        const U p=static_cast<U>(m)*m+2-fib[i]-fib[j]*fib[j];
        assert(static_cast<U>(m-1)*(m-1)<p && p<static_cast<U>(m)*m);
        certify(p); ++rank;
    }
    assert(rank==148925 && 2*rank==indices.size());
    for(const auto& [p,c] : nodes) {
        std::cout << p << ' ' << c.g;
        for(auto q:c.factors) std::cout << ' ' << q;
        std::cout << '\n';
    }
    std::cerr << "roots " << rank << " Lucas nodes " << nodes.size() << '\n';
}
