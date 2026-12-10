// Recursive counts on short exponent intervals, session sess-20261210-0100-a62e.
// Compile with g++ -O3 -std=c++17 verify.cpp -o verify and run ./verify.
// This arithmetic certificate uses no files, floating point or unproved distribution estimate.
// The full-period survivor bound is an input, not established by this computation.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <map>
#include <numeric>
#include <stdexcept>
#include <vector>
using Z = std::int64_t;
using std::min;
using std::max;
constexpr Z N = 137561852302875LL, L = 40000000000000000LL, scale = 4096;
void check(bool p) { if (!p) throw std::runtime_error("failed audit"); }

int main() {
    // A sieve of Eratosthenes, iterative orders, and independent trial factorization.
    std::vector<bool> prime(9240, true);
    for (int a=2; a*a<=9239; ++a) if (prime[a])
        for (int b=a*a; b<=9239; b+=a) prime[b]=false;
    std::map<Z,Z> groups;
    int total=0, covered=0;
    for (int p=7; p<=9239; p+=4) if (prime[p]) {
        int m=1, state=9%p;
        while (state!=1) { state=state*9%p; ++m; check(m<p); }
        ++total;
        if (N%m==0) { ++covered; continue; }
        int q=0, v=m/static_cast<int>(std::gcd<Z>(N,m));
        for (int j=2; j<=v; ++j) while (v%j==0) { q=j; v/=j; }
        check(q>=2 && prime[q] && (N/std::gcd<Z>(N,m))%q && m%q==0);
        ++groups[q];
    }
    check(total==575 && covered==123 && groups.size()==222);
    std::vector<Z> z{0,1};
    while (z.back()<L) z.push_back(min(L,z.back()+max<Z>(1,z.back()/scale)));
    auto low=z, high=z, nextLow=z, nextHigh=z;
    std::cout << "{\"N\":" << N << ",\"L\":" << L
              << ",\"scale\":" << scale << ",\"grid\":" << z.size() << ",\"trace\":[";
    bool first=true;
    for (auto [q,k] : groups) {
        check(k>0 && k<q);
        std::size_t i=0;
        for (std::size_t j=0; j<z.size(); ++j) {
            Z n=z[j], d=n/q, r=n%q;
            while (z.at(i+1)<=d) ++i;
            check(z[i]<=d && d+1<=z[i+1]);
            Z a=max(low[i],low[i+1]-(z[i+1]-d));
            Z b=max(low[i],low[i+1]-(z[i+1]-d-1));
            Z A=min(high[i+1],high[i]+(d-z[i]));
            Z B=min(high[i+1],high[i]+(d+1-z[i]));
            check(0<=a && a<=A && A<=d && a<=b && A<=B && b<=B && B<=d+1);
            // For h classes the smallest feasible number of long intervals is
            // max(0,h+r-q) and the largest is min(h,r). Here h=k or h=q-k.
            // Every weighted sum is <= q*(d+1) <= L+q.
            Z bn=max<Z>(k+r-q,0)*b+min(k,q-r)*a;
            Z bx=min(k,r)*B+max<Z>(k-r,0)*A;
            Z gn=max<Z>(r-k,0)*b+min(q-k,q-r)*a;
            Z gx=min(q-k,r)*B+max<Z>(q-k-r,0)*A;
            nextLow[j]=max(low[j]-bx,gn);
            nextHigh[j]=min(high[j]-bn,gx);
            check(0<=nextLow[j] && nextLow[j]<=nextHigh[j] && nextHigh[j]<=n);
        }
        low.swap(nextLow);
        high.swap(nextHigh);
        std::cout << (first ? "" : ",") << "[" << q << "," << k << ","
                  << low.back() << "," << high.back() << "]";
        first=false;
    }
    std::cout << "]}\n";
    check(low.back()>0 && high.back()<=L);
}
