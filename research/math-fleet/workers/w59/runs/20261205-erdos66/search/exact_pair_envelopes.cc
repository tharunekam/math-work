// Enumerate six donor deletions by exact two-point eligibility after a seam core.
// Input: H4382 donor. Optional arguments select [first_core,last_core).
// Output: sorted six-deletion presentations and their singly eligible counts.
#include <algorithm>
#include <array>
#include <bit>
#include <bitset>
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>

namespace {
constexpr int H = 4382, K = 346, min_row = 64, words = (K+63)/64;
using Mask = std::array<std::uint64_t,words>;
using Core = std::array<int,4>;
using Rows = std::array<int,H+1>;
using Set = std::array<bool,H+1>;
using Pair = std::array<short,2>;
struct Rule {
    int row, excess;
    Mask endpoints;
};
struct Eligibility {
    bool described = false, enumerated = false;
    std::vector<Rule> rules;
    std::vector<Pair> pairs;
};

std::array<int,K> points;
Rows index_of, original, low, high;
Set donor;
std::array<Mask,H+1> original_hits;
std::array<std::vector<int>,H> blockers;
std::uint64_t total_cores, presentations, kept;

void add(Mask &m, int i) { m[i/64] |= std::uint64_t{1} << (i%64); }
void remove(Mask &m, int i) { m[i/64] &= ~(std::uint64_t{1} << (i%64)); }
bool has(const Mask &m, int i) { return (m[i/64] >> (i%64)) & 1; }
template<class F> void each(const Mask &m, F visit) {
    for (int k=0; k<words; ++k)
        for (auto w=m[k]; w; w&=w-1)
            visit(64*k + std::countr_zero(w));
}

struct Analysis {
    const Core &removed;
    Set base = donor, envelope{};
    Rows counts = original, envelope_counts{};
    std::array<Mask,H+1> hits = original_hits;
    Mask active{};
    std::array<Eligibility,H> insertion;
    std::bitset<H+1> forward, reverse;
    int base_eligible = 0;

    explicit Analysis(const Core &core): removed(core) {
        for (int d:core) base[d] = false;
        for (int i=0; i<K; ++i) if (base[points[i]]) add(active,i);
        for (int d:core) for (int i=0; i<K; ++i) {
            int y=points[i], n=d+y;
            if (n<=H) {
                counts[n] -= base[y] ? 2 : 1;
                remove(hits[n],i);
            }
        }
        envelope=base;
        for (int x=0; x<H; ++x) if (!donor[x]) {
            bool legal=true;
            for (int n:blockers[x]) {
                int y=n-x;
                if (counts[n] + 2*(y>=0 && base[y]) + (x==y) > high[n]) {
                    legal=false; break;
                }
            }
            envelope[x]=legal;
            base_eligible+=legal;
        }
        for (int x=0; x<H; ++x) if (envelope[x]) {
            forward.set(x); reverse.set(H-x);
        }
    }

    Eligibility &describe(int x) {
        auto &v=insertion[x];
        if (v.described) return v;
        v.described=true;
        for (int n:blockers[x]) {
            int y=n-x;
            bool partner=y>=0 && base[y];
            int excess=counts[n] + 2*partner + (x==y) - high[n];
            if (excess<=0) continue;
            auto mask=hits[n];
            if (partner) add(mask,index_of[y]);
            for (int i=0; i<words; ++i) mask[i]&=active[i];
            v.rules.push_back({n,excess,mask});
        }
        return v;
    }

    // Exact loss of ordered pairs when deleting two distinct active donors.
    bool legal(int x, int t, int s) {
        if (donor[x]) return base[x] && x!=points[t] && x!=points[s];
        if (envelope[x]) return true;
        for (const auto &r:describe(x).rules) {
            int loss = has(r.endpoints,t) ? 2-(r.row==2*points[t]) : 0;
            if (has(r.endpoints,s) && points[t]+points[s]!=r.row)
                loss += 2-(r.row==2*points[s]);
            if (loss<r.excess) return false;
        }
        return true;
    }

    // x is a non-donor outside the four-deletion envelope. At least one of
    // t,s must hit its first violated row. For every such t, intersect the
    // exact sets of second donors that finish repairing each violated row.
    const std::vector<Pair> &choices(int x) {
        auto &v=describe(x);
        if (v.enumerated) return v.pairs;
        v.enumerated=true;
        const auto &first=v.rules.front().endpoints;
        each(first,[&](int t) {
            Mask possible=active;
            remove(possible,t);
            for (const auto &r:v.rules) {
                int need=r.excess-(has(r.endpoints,t) ? 2-(r.row==2*points[t]) : 0);
                if (need<=0) continue;
                Mask fix=r.endpoints;
                int y=r.row-points[t];
                if (y>=0 && index_of[y]>=0) remove(fix,index_of[y]);
                if (need>1 && r.row%2==0 && index_of[r.row/2]>=0)
                    remove(fix,index_of[r.row/2]);
                bool any=false;
                for (int k=0; k<words; ++k) {
                    possible[k]&=fix[k]; any |= possible[k]!=0;
                }
                if (!any) return;
            }
            each(possible,[&](int s) {
                if (s<t && has(first,s)) return;
                v.pairs.push_back({static_cast<short>(std::min(t,s)),
                                   static_cast<short>(std::max(t,s))});
            });
        });
        return v.pairs;
    }

    bool potentially_present(int x) {
        return envelope[x] || (!donor[x] && !choices(x).empty());
    }

    int old_count(int n, int id) const {
        int a=points[id/K], b=points[id%K], v=envelope_counts[n];
        if (a<=n && envelope[n-a]) v-=2-(2*a==n);
        if (b<=n && envelope[n-b] && n-b!=a) v-=2-(2*b==n);
        return v;
    }

    std::vector<int> initial_pairs(int n) {
        std::vector<int> candidates;
        if (n<0 || envelope_counts[n]>=low[n]) {
            each(active,[&](int t) {
                each(active,[&](int s) { if(t<s) candidates.push_back(t*K+s); });
            });
            return candidates;
        }
        std::vector<unsigned short> gain(K*K);
        for (int x=0; 2*x<=n; ++x) {
            int y=n-x;
            if (y>=H || (donor[x]&&!base[x]) || (donor[y]&&!base[y])) continue;
            if (envelope[x] && envelope[y]) continue;
            int soft=envelope[x] ? y : x, other=envelope[x] ? x : y;
            for (auto [t,s]:choices(soft)) if (legal(other,t,s)) {
                int id=t*K+s;
                if (!gain[id]) candidates.push_back(id);
                gain[id]+=2-(x==y);
            }
        }
        std::erase_if(candidates,[&](int i) {return old_count(n,i)+gain[i]<low[n];});
        return candidates;
    }

    // The remaining necessary floors are few. Build the list of genuinely
    // new pair types only once per needed row. Test each candidate against
    // the exact maximal superset, including all insertable/insertable pairs.
    void filter_row(int n, std::vector<int> &candidates) {
        std::vector<std::array<int,2>> options;
        bool prepared=false;
        std::erase_if(candidates,[&](int id) {
            int value=old_count(n,id);
            if (value>=low[n]) return false;
            if (!prepared) {
                for (int x=0; 2*x<=n; ++x) {
                    int y=n-x;
                    if (y<H && !(envelope[x]&&envelope[y]) &&
                        potentially_present(x) && potentially_present(y))
                        options.push_back({x,y});
                }
                prepared=true;
            }
            for (auto [x,y]:options) if (legal(x,id/K,id%K) && legal(y,id/K,id%K)) {
                value+=2-(x==y);
                if (value>=low[n]) return false;
            }
            return true;
        });
    }

    void run() {
        ++total_cores;
        presentations+=(K-4)*(K-5)/2;
        std::vector<int> rows;
        for (int n=min_row; n<=H; ++n) if (counts[n]<low[n]+4) {
            envelope_counts[n]=static_cast<int>((forward & (reverse>>(H-n))).count());
            if (envelope_counts[n]<low[n]+4) rows.push_back(n);
        }
        std::sort(rows.begin(),rows.end(),[&](int a,int b) {
            int u=envelope_counts[a]-low[a], v=envelope_counts[b]-low[b];
            return u!=v ? u<v : a<b;
        });
        int first=rows.empty() ? -1 : rows.front();
        auto candidates=initial_pairs(first);
        for (int n:rows) {
            if (candidates.empty()) break;
            if (n==first && envelope_counts[n]<low[n]) continue;
            filter_row(n,candidates);
        }
        for (int id:candidates) {
            int t=id/K,s=id%K, eligible=base_eligible;
            for (int x=0; x<H; ++x)
                if (!donor[x] && !envelope[x] && legal(x,t,s)) ++eligible;
            std::array<int,6> d{removed[0],removed[1],removed[2],removed[3],points[t],points[s]};
            std::sort(d.begin(),d.end());
            for (int x:d) std::cout<<x<<'\t';
            std::cout<<eligible<<'\n';
        }
        kept+=candidates.size();
    }
};
}

int main(int argc,char **argv) {
    int first=0, last=77520, h,k;
    if (argc==3) {first=std::stoi(argv[1]); last=std::stoi(argv[2]);}
    else if (argc!=1) return 2;
    if (first<0 || last>77520 || first>=last) return 2;
    if (!(std::cin>>h>>k) || h!=H || k!=K) return 2;
    index_of.fill(-1);
    for (int i=0; i<K; ++i) {
        int x;
        if (!(std::cin>>x) || x<0 || x>=H || donor[x]) return 2;
        points[i]=x; index_of[x]=i; donor[x]=true;
    }
    for (int i=0; i<K; ++i) for (int y:points) {
        int n=points[i]+y;
        if (n<=H) {++original[n]; add(original_hits[n],i);}
    }
    for (int n=min_row; n<=H; ++n) {
        int k=std::bit_width(static_cast<unsigned>(n+1))-1, r=0;
        while (r*r<k) ++r;
        low[n]=2*(k-r); high[n]=2*(k+r);
        if (n<H && (original[n]<low[n] || original[n]>high[n])) return 2;
    }
    if (original[H]!=high[H]+8 || donor[H/2]) return 2;
    for (int x=0; x<H; ++x) if (!donor[x]) for (int n=min_row; n<=H; ++n) {
        int y=n-x;
        if (original[n]+2*(y>=0 && donor[y])+(x==y)>high[n]) blockers[x].push_back(n);
    }
    std::vector<std::array<int,2>> pairs;
    for (int x=1; 2*x<H; ++x) if (donor[x] && donor[H-x]) pairs.push_back({x,H-x});
    if (pairs.size()!=20) return 2;
    int serial=0;
    for (int a=0;a<20;++a) for (int b=a+1;b<20;++b)
    for (int c=b+1;c<20;++c) for (int d=c+1;d<20;++d)
    for (int mask=0;mask<16;++mask,++serial) {
        if (serial<first || serial>=last) continue;
        Core core{pairs[a][mask&1],pairs[b][mask>>1&1],pairs[c][mask>>2&1],pairs[d][mask>>3]};
        Analysis(core).run();
    }
    std::cerr<<"cores "<<total_cores<<", deletion presentations "<<presentations
             <<", maximal survivor presentations "<<kept<<'\n';
}
