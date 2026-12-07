// Stream the last 23# wheel from 19# to keep memory below twenty megabytes.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <vector>
using U = std::uint32_t;

bool prime(U n) {
    if (n < 2) return false;
    for (U d=2; d*d<=n; ++d) if (!(n%d)) return false;
    return true;
}

struct Rank {
    U r, best=0, count=0, first=0;
    void accept(U a,U b) {
        U span=b-a;
        if (span>best) { best=span;count=1;first=a; }
        else if (span==best) ++count;
    }
};

int main() {
    std::vector<U> unit={0};
    U Q=1;
    std::cout << "x,Q,phi,r,maxGap,D,occurrences,first\n";
    for (U p=2;p<=23;++p) {
        if (!prime(p)) continue;
        U next=p+1; while (!prime(next)) ++next;
        std::vector<Rank> ranks={{1}};
        for (U x=p;x<next;++x) {
            U r=1;
            for (U j=x+1;j<=2*x;++j) if (prime(j)) ++r;
            ranks.push_back({r});
        }
        const U phi=U(unit.size())*(p-1), newQ=Q*p;
        std::vector<U> out,first,ring(16);
        if (p<23) out.reserve(phi);
        U n=0;
        auto pass=[&](U v) {
            for (auto &row:ranks) if (n>=row.r) {
                U a=ring[(n-row.r)%16];
                if (a<newQ) row.accept(a,v);
            }
            ring[n%16]=v;
            if (n<16) first.push_back(v);
            ++n;
        };
        for (U i=0;i<p;++i) for (U u:unit) {
            U v=i*Q+u;
            if (!(v%p)) continue;
            if (p<23) out.push_back(v);
            pass(v);
        }
        if (n!=phi) return 1;
        U cap=0;for (const auto &row:ranks) cap=std::max(cap,row.r);
        if (cap>=16) return 2;
        for (U j=0;j<cap;++j) {
            U value=first[j%phi]+(1+j/phi)*newQ;
            pass(value);
        }
        for (U x=p;x<next;++x) {
            const auto &s=ranks[x-p+1];
            std::cout << x << ',' << newQ << ',' << phi << ',' << s.r << ',' << ranks[0].best
                      << ',' << s.best << ',' << s.count << ',' << s.first << '\n';
        }
        Q=newQ;unit.swap(out);
    }
}

