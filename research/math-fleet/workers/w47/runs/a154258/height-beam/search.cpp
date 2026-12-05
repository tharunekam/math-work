#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <set>
#include <stdexcept>
#include <vector>

using U = std::uint64_t;
using Wide = unsigned __int128;
struct State { U r; std::vector<unsigned> surviving; };
struct Choice { unsigned count, parent; U representative; };
constexpr std::array<unsigned,13> primes{3,5,7,11,13,17,19,23,29,31,37,41,43};

U modular_power(U a, U e, U m) {
    U acc = 1;
    for (; e; e >>= 1) {
        if (e & 1) acc = Wide(acc) * a % m;
        a = Wide(a) * a % m;
    }
    return acc;
}
bool is_prime(U n) {
    if (n < 2) return false;
    for (U p : primes) if (n % p == 0) return n == p;
    if (n % 2 == 0) return n == 2;
    U d = n-1;
    while (!(d & 1)) d >>= 1;
    for (U a : {2,325,9375,28178,450775,9780504,1795265022}) {
        if (a % n == 0) continue;
        U v = modular_power(a%n,d,n);
        if (v == 1 || v == n-1) continue;
        bool passed=false;
        for (U e=d*2; e<n-1; e*=2) {
            v=Wide(v)*v%n;
            if (v==n-1) { passed=true; break; }
        }
        if (!passed) return false;
    }
    return true;
}
U first_in_band(U r, U m, U lo) {
    if (r >= lo) return r;
    return r + ((lo-r+m-1)/m)*m;
}
int main(int argc, char** argv) {
    if (argc != 6) return 2;
    const U lo = std::stoull(argv[1]), hi = std::stoull(argv[2]);
    const unsigned parity = std::stoul(argv[3]), width = std::stoul(argv[4]), layers = std::stoul(argv[5]);
    if (lo<5 || hi<lo || hi>(1ULL<<60) || parity>1 || !width || !layers || layers>primes.size()) return 2;
    std::vector<U> fib{1,2};
    while (fib.back()<=hi) fib.push_back(fib.back()+fib[fib.size()-2]);
    std::set<U> shift_set;
    for (U a : fib) for (U b : fib) {
        Wide shift = Wide(a)+Wide(b)*b;
        if (shift<=hi-3 && ((a|b)&1) && (U(shift)&1)!=parity) shift_set.insert(U(shift));
    }
    std::vector<U> shifts(shift_set.begin(),shift_set.end());
    std::vector<unsigned> indices(shifts.size()); std::iota(indices.begin(),indices.end(),0);
    std::vector<State> states{{parity,indices}};
    U mod = 2;
    for (unsigned it=0;it<layers;++it) {
        unsigned p=primes[it]; U next_mod=mod*p;
        std::vector<unsigned> shift_residue;
        for (U shift : shifts) shift_residue.push_back(shift%p);
        std::vector<Choice> options;
        for (unsigned j=0;j<states.size();++j) {
            const auto& st=states[j]; std::array<unsigned,43> hist{};
            for (unsigned k : st.surviving) ++hist[shift_residue[k]];
            for (unsigned t=0;t<p;++t) {
                U r=st.r+t*mod;
                if (first_in_band(r,next_mod,lo)<=hi)
                    options.push_back({unsigned(st.surviving.size()-hist[r%p]),j,r});
            }
        }
        auto cmp=[](const Choice& a,const Choice& b){return a.count<b.count || (a.count==b.count && a.representative<b.representative);};
        if (options.size()>width) { std::nth_element(options.begin(),options.begin()+width,options.end(),cmp); options.resize(width); }
        std::sort(options.begin(),options.end(),cmp);
        std::vector<State> next;
        for (auto ch : options) {
            State st{ch.representative,{}}; st.surviving.reserve(ch.count);
            for (unsigned k : states[ch.parent].surviving)
                if (shift_residue[k]!=st.r%p) st.surviving.push_back(k);
            next.push_back(std::move(st));
        }
        states=std::move(next); mod=next_mod;
        if (states.empty()) return 3;
    }
    unsigned best=shifts.size()+1; U tested=0,winner=0;
    for (auto& st:states) for (U n=first_in_band(st.r,mod,lo); n<=hi; n+=mod) {
        ++tested; unsigned count=0;
        for (unsigned j=0;j<layers;++j) if(n>=primes[j] && shift_set.count(n-primes[j])) ++count;
        for (unsigned k:st.surviving) {
            if (shifts[k]>n-3 || count>=best) break;
            if (is_prime(n-shifts[k])) ++count;
        }
        if (count<best) {
            winner=n; best=count;
            std::cout<<"minimum "<<n<<" "<<best<<" "<<tested<<'\n'<<std::flush;
            if (!best) return 1;
        }
    }
    std::cout<<"summary "<<lo<<" "<<hi<<" "<<parity<<" "<<width<<" "<<layers<<" "<<mod<<" "<<states.size()<<" "<<tested<<" "<<winner<<" "<<best<<'\n';
}
