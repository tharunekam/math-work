#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <limits>
#include <string>
#include <vector>

using U64 = std::uint64_t;
using U128 = unsigned __int128;

std::string dec(U128 n) {
    std::string s;
    do { s.push_back(char('0' + n % 10)); n /= 10; } while (n);
    std::reverse(s.begin(), s.end()); return s;
}

struct Counts {
    U64 tuples = 0;
    U64 direct_positive = 0;
    U64 reconstructed = 0;
    U64 integer_candidates = 0;
};

void output(U64 k, U128 p, U128 r, U128 q, Counts& c) {
    if (p == r || p == q || r == q || q % 4 != 1 || q <= k) return;
    ++c.integer_candidates;
    // p and one of r/q come from a sieve. The reconstructed factor is
    // intentionally NOT called prime here; independent unbounded-integer
    // validation of the full sigma identity and primality must follow.
    std::cout << "candidate\t" << k << '\t' << dec(p) << '\t'
              << dec(r) << '\t' << dec(q) << '\n';
}

void reconstruct(U64 k, U64 p0, U64 q0, U64 second, Counts& c) {
    if (q0 % 4 != 1) return;
    U128 p=p0, q=q0;
    U128 B=U128(k)*(p*p+p+1);
    U128 d=p*p-U128(k)*(p+1);
    if (q*d <= B) return;
    U128 H=q*d-B;
    U128 U=B*(q+1);
    U128 W=U-k+1;
    // H*r^2-U*r-W=0, and 0<W<U. An integer positive root must
    // satisfy U/H < r < U/H+1; hence it equals floor(U/H)+1.
    // The strict upper bound follows from r-U/H=W/(H*r)<1,
    // since H*r>U>W. Verify the equation; do not trust rounding.
    U128 r=U/H+1;
    if (r <= second) return;
    ++c.reconstructed;
    U128 residual=H-U%H;
    if (residual*r != W) return;
    output(k,p,r,q,c);
}

int main(int argc, char** argv) {
    if (argc != 3) return 2;
    U64 lower=std::stoull(argv[1]), K=std::stoull(argv[2]);
    // Bounds below make every arithmetic quantity used in the search fit
    // in unsigned __int128. Candidate validation is additionally repeated
    // with unbounded Python integers before any primality/solution claim.
    if (K > 4095 || lower >= K) return 2;
    U64 top=3*K*(K+2)+1;
    std::vector<bool> composite(top+1);
    for (U64 i=2;i*i<=top;++i) if (!composite[i])
        for (U64 j=i*i;j<=top;j+=i) composite[j]=true;
    std::vector<U64> primes;
    for (U64 p=5;p<=top;p+=2) if (!composite[p]) primes.push_back(p);
    Counts total;
    U64 first=std::max<U64>(3,lower+1);
    if (!(first&1)) ++first;
    for (U64 k=first;k<=K;k+=2) {
        Counts c;
        for (auto it=std::upper_bound(primes.begin(),primes.end(),k);
             it!=primes.end() && *it<3*k; ++it) {
            U64 l=*it;
            U64 bound=1+(2*k*l+k-1)/(l-k-1);
            for (auto jt=it+1;jt!=primes.end() && *jt<=bound;++jt) {
                U64 s=*jt;
                ++c.tuples;
                U128 p=l,r=s,A=p*p*r*r;
                U128 S=(p*p+p+1)*(r*r+r+1), T=S-A;
                if (A>U128(k)*T) {
                    ++c.direct_positive;
                    U128 D=A-U128(k)*T,N=1+U128(k)*(S-1);
                    if (N%D==0 && N/D>s) output(k,p,r,N/D,c);
                }
                reconstruct(k,s,l,s,c);  // exceptional q is the least prime
                reconstruct(k,l,s,s,c);  // exceptional q is the middle prime
            }
        }
        total.tuples+=c.tuples;
        total.direct_positive+=c.direct_positive;
        total.reconstructed+=c.reconstructed;
        total.integer_candidates+=c.integer_candidates;
        std::cout << "k\t" << k << '\t' << c.tuples << '\t'
                  << c.direct_positive << '\t' << c.reconstructed << '\t'
                  << c.integer_candidates << '\n';
    }
    std::cout << "total\t" << lower << '\t' << K << '\t' << total.tuples
              << '\t' << total.direct_positive << '\t'
              << total.reconstructed << '\t' << total.integer_candidates << '\n';
}
