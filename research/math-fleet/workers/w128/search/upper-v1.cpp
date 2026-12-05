// Certify r4(n) upper bounds in ascending n; the input gives proposed bounds only.
// Build: g++ -O3 -std=c++20 -march=native -fopenmp upper.cpp -o upper
#include <algorithm>
#include <array>
#include <bit>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>
#ifdef __BMI2__
#include <immintrin.h>
#endif
using U64 = uint64_t;
using Mask = unsigned __int128;
constexpr int MAX = 90;
using Row = std::array<int, MAX + 2>;

static inline Mask bit(int p) { return Mask(1) << p; }
static inline Mask below(int p) { return bit(p) - 1; }
static inline int first(Mask m) {
    U64 lo = static_cast<U64>(m);
    return lo ? std::countr_zero(lo) : 64 + std::countr_zero(static_cast<U64>(m >> 64));
}
static inline int size(Mask m) {
    return std::popcount(static_cast<U64>(m)) + std::popcount(static_cast<U64>(m >> 64));
}
static inline U64 compact_even(U64 x) {
#ifdef __BMI2__
    return _pext_u64(x, 0x5555555555555555ULL);
#else
    x &= 0x5555555555555555ULL;
    x = (x | (x >> 1)) & 0x3333333333333333ULL;
    x = (x | (x >> 2)) & 0x0f0f0f0f0f0f0f0fULL;
    x = (x | (x >> 4)) & 0x00ff00ff00ff00ffULL;
    x = (x | (x >> 8)) & 0x0000ffff0000ffffULL;
    return (x | (x >> 16)) & 0xffffffffULL;
#endif
}
struct Counts { U64 jobs=0, nodes=0, ruled_by_domain=0, ruled_by_count=0, solutions=0; };
struct Search {
    int n, k, nr, free_end;
    Row span{}, positions{}, high{};
    std::vector<std::array<int,4>> aps;
    std::array<Mask,MAX> partner{};
    std::array<U64,MAX> right_double{};
    Counts stats;
    Mask witness = 0;

    Search(int length, int count, const Row& prior, int anchors) : n(length), k(count) {
        nr = std::min(anchors, k-1);
        free_end = k-nr;
        for (int j=1; j<=k; ++j) {
            int width=1;
            while (width < n && prior[width] < j) ++width;
            span[j]=width-1;  // lower bound on last minus first of j selected positions
        }
        for (int d=1;3*d<n;++d)
            for (int a=0;a+3*d<n;++a) aps.push_back({a,a+d,a+2*d,a+3*d});
    }
    void right_jobs(int rank, Mask right, std::vector<Mask>& jobs) {
        if (rank < free_end) {jobs.push_back(right); return;}
        int lo=span[rank+1], hi=n-1;
        for (int j=rank+1;j<k;++j) hi=std::min(hi,positions[j]-span[j-rank+1]);
        for (int x=lo;x<=hi;++x) {
            positions[rank]=x;
            bool bad=false;
            for (int d=1;x+3*d<n;++d) {
                if ((right&bit(x+d)) && (right&bit(x+2*d)) && (right&bit(x+3*d))) {bad=true; break;}
            }
            if (!bad) right_jobs(rank-1,right|bit(x),jobs);
        }
    }
    void visit(int i, int last, U64 history, Mask selected, Mask allowed, const Row& lower) {
        ++stats.nodes;
        if (i == free_end) {++stats.solutions; witness=selected; return;}
        if (size(allowed)<free_end-i) {++stats.ruled_by_count;return;}
        Mask range=allowed & below(high[i]+1) & ~below(lower[i]);
        if (!range) {++stats.ruled_by_domain;return;}
        while (range) {
            int x=first(range);
            range &= range-1;
            int dx=x-last;
            U64 past=(dx>=64 ? 0 : history << dx) | 1;
            // Four freely chosen points: future endpoint x+d when x-d,x-2d were selected.
            // One right anchor: future penultimate x+d when x-d is selected and x+2d is anchored.
            U64 offsets = past & (compact_even(past) | right_double[x]);
            Mask future=allowed & ~below(x+1) & ~partner[x] & ~(Mask(offsets)<<x);
            if (i+1 < free_end && size(future)<free_end-i-1) {++stats.ruled_by_count;continue;}
            Row next;
            bool possible=true;
            for (int j=i+1;j<free_end;++j) {
                next[j]=std::max(lower[j],x+span[j-i+1]);
                if (next[j]>high[j]) {possible=false;break;}
            }
            if (possible) visit(i+1,x,past,selected|bit(x),future,next);
            else ++stats.ruled_by_domain;
        }
    }
    void solve(Mask right) {
        ++stats.jobs;
        Mask tmp=right;
        for (int i=free_end;i<k;++i) {positions[i]=first(tmp); tmp &= tmp-1;}
        partner.fill(0);
        Mask blocked=0;
        for (auto &ap : aps) {
            Mask line=bit(ap[0])|bit(ap[1])|bit(ap[2])|bit(ap[3]);
            Mask fixed=line&right, missing=line&~right;
            int hits=size(fixed);
            if (hits==3) blocked|=missing;
            if (hits==2) {
                int a=first(missing), b=first(missing&(missing-1));
                partner[a]|=bit(b); partner[b]|=bit(a);
            }
        }
        if (blocked&1) {++stats.ruled_by_domain;return;}
        Row lower;
        for (int x=0;x<positions[free_end];++x)
            right_double[x]=compact_even(static_cast<U64>(right>>x));
        for (int i=1;i<free_end;++i) {
            lower[i]=span[i+1]; high[i]=n-1;
            for (int j=free_end;j<k;++j) high[i]=std::min(high[i],positions[j]-span[j-i+1]);
        }
        // Reflection exchanges first and last gaps. Keep the orientation first gap <= last gap.
        if (free_end>1 && nr>=2) high[1]=std::min(high[1],n-1-positions[k-2]);
        Mask allowed=(below(positions[free_end]) & ~Mask(1)) & ~blocked & ~partner[0];
        visit(1,0,1,right|1,allowed,lower);
    }
};

#ifndef FOUR_TERM_SEARCH_LIBRARY
int main(int argc,char** argv) {
    if (argc<2) {std::cerr<<"upper targets.tsv [through<=90] [right anchors=4]\n"; return 2;}
    const int end=argc>2?std::stoi(argv[2]):MAX, anchors=argc>3?std::stoi(argv[3]):4;
    if (end<1 || end>MAX || anchors<1 || anchors>8) return 2;
    std::ifstream file(argv[1]); Row prior{}; int ix, target;
    std::cout<<"n\tupper\tmethod\tright_configs\tsearch_nodes\tdomain_prunes\tcount_prunes\tcounterexamples\tseconds\n";
    for (int n=1;n<=end;++n) {
        if (!(file>>ix>>target) || ix!=n || (n==1 && target!=1) || target<prior[n-1] || target>prior[n-1]+1) return 2;
        auto start=std::chrono::steady_clock::now();
        U64 jobs=0,nodes=0,domain=0,counts=0,solutions=0; Mask witness=0;
        if (target==prior[n-1]) {
            Search base(n,target+1,prior,anchors);
            std::vector<Mask> tasks;
            base.positions[base.k-1]=n-1;
            base.right_jobs(base.k-2,bit(n-1),tasks);
            #pragma omp parallel for schedule(dynamic,1) if(n>=45) reduction(+:jobs,nodes,domain,counts,solutions)
            for (size_t i=0;i<tasks.size();++i) {
                Search run=base; run.solve(tasks[i]);
                jobs+=run.stats.jobs; nodes+=run.stats.nodes; domain+=run.stats.ruled_by_domain;
                counts+=run.stats.ruled_by_count; solutions+=run.stats.solutions;
                if (run.witness) {
                    #pragma omp critical
                    witness=run.witness;
                }
            }
        }
        const bool deletion=target==prior[n-1]+1;
        std::cout<<n<<'\t'<<target<<'\t'<<(deletion?"deletion":"exhaustive")
                 <<'\t'<<jobs<<'\t'<<nodes<<'\t'<<domain<<'\t'<<counts<<'\t'<<solutions<<'\t'
                 <<std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count()<<std::endl;
        if (solutions) {std::cerr<<"counterexample:";for(int x=0;x<n;++x) if (witness&bit(x)) std::cerr<<' '<<x+1;std::cerr<<'\n';return 1;}
        prior[n]=target;
    }
}
#endif
