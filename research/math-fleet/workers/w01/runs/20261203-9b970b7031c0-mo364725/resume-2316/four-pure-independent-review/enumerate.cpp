// Enumerate all Boolean subsets of each allowed preimage and test exact image coverage.
#include <cstdint>
#include <cstdio>
#include <iostream>
#include <vector>
using U=std::uint32_t;
struct Record { U required; U parity; };
int main() {
    U fixed,optional,forbid_count,rec_count,rep_count;
    if (!(std::cin>>fixed>>optional>>forbid_count>>rec_count>>rep_count)) return 1;
    std::vector<U> units(forbid_count);
    for (U &x:units) std::cin>>x;
    std::vector<Record> records(rec_count);
    for (auto &e:records) std::cin>>e.required>>e.parity;
    for (U a=0;a<rep_count;++a) {
        U n,tag;
        std::cin>>tag>>n;
        std::vector<U> fibers(n);
        U domain=optional;
        for (U &f:fibers) { std::cin>>f; domain|=f; }
        std::vector<U> local_units;
        for (auto u:units) if (!(u & ~(fixed|domain))) local_units.push_back(u);
        std::vector<Record> local_records;
        for (auto r:records) if (r.parity && !(r.required & ~(fixed|domain))) local_records.push_back(r);
        std::uint64_t eligible=0,free=0;
        std::vector<U> survivors;
        U subset=domain;
        while(true) {
            U mask=fixed|subset;
            bool full=true;
            for (auto f:fibers) if (!(f&mask)) {full=false;break;}
            if (full) {
                ++eligible;
                bool unit=false;
                for (auto u:local_units) if ((u & mask)==u) {unit=true;break;}
                if (!unit) {
                    ++free;
                    U echelon[32]={};
                    unsigned rank=0;
                    for (auto r:local_records) if (!(r.required & ~mask)) {
                        U v=r.parity;
                        while(v) {
                            unsigned h=31-__builtin_clz(v);
                            if (!echelon[h]) {echelon[h]=v; ++rank; break;}
                            v^=echelon[h];
                        }
                    }
                    if (rank+4==static_cast<unsigned>(__builtin_popcount(mask))) survivors.push_back(mask);
                }
            }
            if (!subset) break;
            subset=(subset-1)&domain;
        }
        std::cout<<tag<<' '<<eligible<<' '<<free<<' '<<survivors.size();
        for (auto m:survivors) std::cout<<' '<<m;
        std::cout<<'\n';
    }
}
