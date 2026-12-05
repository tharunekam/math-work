// Certify r4(n) upper bounds in ascending n; the input gives proposed bounds only.
// Build: g++ -O3 -std=c++20 -march=native -fopenmp upper.cpp -o upper
#include <algorithm>
#include <cstring>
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
using Lows = std::array<uint8_t, 64>;
static inline Lows new_lows(const Lows& old, const Lows& spacing, int x) {
    Lows result;
    for (int t=0;t<64;++t) result[t]=std::max<unsigned>(old[t],x+spacing[t]);
    return result;
}
struct Counts { U64 jobs=0, nodes=0, ruled_by_domain=0, ruled_by_count=0, solutions=0; };
struct Search {
    int n, k, nr, free_end;
    Row span{}, positions{}, high{};
    std::vector<std::array<int,4>> aps;
    std::array<Mask,MAX> partner{};
    std::array<U64,MAX> right_double{};
    std::array<Lows,64> spacing{};
    std::array<Mask,MAX+1> ge{}, le{};
    int origin;
    std::array<U64,MAX+1> ge64{}, le64{}, partner64{};
    int prefix_depth=0;
    std::array<int,4> prefix{};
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
        origin=std::max(0,n-64);
        for (int x=0;x<n;++x) {
            ge[x]=~below(x); le[x]=below(x+1);
            ge64[x]=static_cast<U64>(ge[x]>>origin);
            le64[x]=static_cast<U64>(le[x]>>origin);
        }
        for (int i=0;i<k;++i) for (int j=i+1;j<k;++j) spacing[i][j]=span[j-i+1];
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
    template<bool narrow>
    void visit(int i, int last, U64 history, Mask selected,
               std::conditional_t<narrow,U64,Mask> allowed, const Lows& low) {
        using Word=std::conditional_t<narrow,U64,Mask>;
        if constexpr (!narrow) {
            if (last+1>=origin) {visit<true>(i,last,history,selected,static_cast<U64>(allowed>>origin),low);return;}
        }
        ++stats.nodes;
        if (i==free_end) {++stats.solutions;witness=selected;return;}
        Word candidates;
        if constexpr(narrow) candidates=allowed & le64[high[i]] & ge64[low[i]];
        else candidates=allowed & le[high[i]] & ge[low[i]];
        if(i<=prefix_depth) {
            if constexpr(narrow) candidates &= static_cast<U64>(bit(prefix[i])>>origin);
            else candidates &= bit(prefix[i]);
        }
        if (!candidates) {++stats.ruled_by_domain;return;}
        while(candidates) {
            int x;
            if constexpr(narrow) x=origin+std::countr_zero(candidates);
            else x=first(candidates);
            candidates &= candidates-1;
            if(i+1==free_end) {++stats.solutions;witness=selected|bit(x);continue;}
            int dx=x-last;
            U64 past=(dx>=64 ? 0 : history<<dx)|1;
            U64 offsets=past&(compact_even(past)|right_double[x]);
            Word future;
            if constexpr(narrow) future=allowed & ~le64[x]&~partner64[x]&~(offsets<<(x-origin));
            else future=allowed & ~le[x]&~partner[x]&~(Mask(offsets)<<x);
            int remaining;
            if constexpr(narrow) remaining=std::popcount(future); else remaining=size(future);
            if(remaining<free_end-i-1){++stats.ruled_by_count;continue;}
            Lows next=new_lows(low,spacing[i],x);
            visit<narrow>(i+1,x,past,selected|bit(x),future,next);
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
        Lows lower{};
        for (int x=0;x<n;++x) partner64[x]=static_cast<U64>(partner[x]>>origin);
        for (int x=0;x<positions[free_end];++x)
            right_double[x]=compact_even(static_cast<U64>(right>>x));
        for (int i=1;i<free_end;++i) {
            lower[i]=span[i+1]; high[i]=n-1;
            for (int j=free_end;j<k;++j) high[i]=std::min(high[i],positions[j]-span[j-i+1]);
        }
        // Reflection exchanges first and last gaps. Keep the orientation first gap <= last gap.
        if (free_end>1 && nr>=2) high[1]=std::min(high[1],n-1-positions[k-2]);
        if(nr==1 && prefix_depth>=1 && free_end>=2) {
            // Reflection gives last gap >= fixed first gap, hence an upper bound
            // for rank k-2 and, by its minimum distance, for every earlier rank.
            high[k-2]=std::min(high[k-2],n-1-prefix[1]);
        }
        // This depends only on the fixed right ranks. It subsumes the inner-loop
        // test x + span[j-i+1] <= high[j] at every future rank j.
        for (int i=free_end-1;i>=1;--i) {
            for(int j=i+1;j<free_end;++j) high[i]=std::min(high[i],high[j]-span[j-i+1]);
            if (high[i]<lower[i]) {++stats.ruled_by_domain;return;}
        }
        Mask allowed=(below(positions[free_end]) & ~Mask(1)) & ~blocked & ~partner[0];
        visit<false>(1,0,1,right|1,allowed,lower);
    }
};

#ifndef FOUR_TERM_SEARCH_LIBRARY
struct SplitJob {Mask right; std::array<int,4> prefix;};
static void split_jobs(const Search& base,Mask right,int depth,int i,std::array<int,4>& prefix,
                       std::vector<SplitJob>& jobs) {
    if(i>depth){jobs.push_back({right,prefix}); return;}
    int lo=base.span[i+1], hi=base.n-1;
    Mask points=right;
    for(int j=base.free_end;j<base.k;++j){int y=first(points);points&=points-1;hi=std::min(hi,y-base.span[j-i+1]);}
    for(int t=1;t<i;++t)lo=std::max(lo,prefix[t]+base.span[i-t+1]);
    if(i==1 && base.nr>=2){Mask x=right&~bit(base.n-1);int penult=63-std::countl_zero(static_cast<U64>(x));
        if(static_cast<U64>(x>>64))penult=127-std::countl_zero(static_cast<U64>(x>>64));
        hi=std::min(hi,base.n-1-penult);
    }
    for(int x=lo;x<=hi;++x){prefix[i]=x;split_jobs(base,right,depth,i+1,prefix,jobs);}
}
int main(int argc,char** argv) {
    if (argc<2) {std::cerr<<"upper targets.tsv [through<=90] [right anchors=1]\n"; return 2;}
    const int end=argc>2?std::stoi(argv[2]):MAX, anchors=argc>3?std::stoi(argv[3]):1;
    if (end<1 || end>MAX || anchors<1 || anchors>8) return 2;
    std::ifstream file(argv[1]); Row prior{}; int ix, target;
    std::cout<<"n\tupper\tmethod\tprefix_configs\tsearch_nodes\tdomain_prunes\tcount_prunes\tcounterexamples\tseconds\n";
    for (int n=1;n<=end;++n) {
        if (!(file>>ix>>target) || ix!=n || (n==1 && target!=1) || target<prior[n-1] || target>prior[n-1]+1) return 2;
        auto start=std::chrono::steady_clock::now();
        U64 jobs=0,nodes=0,domain=0,counts=0,solutions=0; Mask witness=0;
        if (target==prior[n-1]) {
            Search base(n,target+1,prior,anchors);
            std::vector<Mask> configs;
            std::vector<SplitJob> tasks;
            base.positions[base.k-1]=n-1;
            base.right_jobs(base.k-2,bit(n-1),configs);
            const int depth=std::min(3,base.free_end-1);
            std::array<int,4> prefix{};
            for(Mask right:configs)split_jobs(base,right,depth,1,prefix,tasks);
            #pragma omp parallel for schedule(dynamic,1) if(n>=45) reduction(+:jobs,nodes,domain,counts,solutions)
            for (size_t i=0;i<tasks.size();++i) {
                Search run=base;run.prefix_depth=depth;run.prefix=tasks[i].prefix;run.solve(tasks[i].right);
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
