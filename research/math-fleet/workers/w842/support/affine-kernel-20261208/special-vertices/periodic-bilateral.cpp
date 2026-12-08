// Exact residue covering for the finite-plane divisor construction for Erickson.
// A set of two moduli sieves progressions; a 64-bit word represents 64 consecutive
// members of one progression. Any remaining member gets an exact individual test.
#include <algorithm>
#include <bit>
#include <cstdint>
#include <iostream>
#include <map>
#include <numeric>
#include <stdexcept>
#include <vector>

using Integer = std::int64_t;
using Word = std::uint64_t;

struct Anchor {
    int size;
    std::vector<Integer> cap;
    Integer maximum = 0;
};

struct Residues {
    const Anchor* anchor;
    int period;
    std::vector<int> missing;
    std::vector<Word> masks;
};

struct Counts {
    Integer by_period = 0;
    Integer by_word = 0;
    Integer by_individual = 0;
    Integer bands = 0;
};

int mod(Integer value, int period) {
    const int rem = static_cast<int>(value % period);
    return rem < 0 ? rem + period : rem;
}

std::vector<int> preceding_primes(int limit) {
    std::vector<bool> prime(limit + 1, true);
    prime[0] = prime[1] = false;
    for (int p = 2; p <= limit / p; ++p)
        if (prime[p])
            for (int j = p * p; j <= limit; j += p) prime[j] = false;
    std::vector<int> prev(limit + 1);
    for (int p = 2; p <= limit; ++p) prev[p] = prime[p] ? p : prev[p-1];
    return prev;
}

int near_ratio(int target) {
    if (target >= 4499059) return 400;
    if (target >= 1049418) return 200;
    if (target >= 64880) return 100;
    if (target >= 27591) return 60;
    if (target >= 14303) return 40;
    return 25;
}

// Each candidate length records all divisors up to max_anchor. The recorded d
// is the true largest eligible divisor, including composite values.
std::vector<Anchor> build_anchors(int lower, int upper, int max_anchor,
                                  const std::vector<int>& prev) {
    const int amin = 2;
    // q need only reach upper/amin, but large fields are unnecessary for small
    // gaps. We retain anchors starting below the verified near-ratio bound.
    const int first_anchor = std::max(amin, near_ratio(lower)/2);
    const int base = upper - prev[(upper-3)/(first_anchor+1)] - 2;
    std::vector<std::vector<int>> divisors(upper - base + 1);
    for (int d = 2; d <= max_anchor; ++d)
        for (int n = (base+d-1)/d*d; n <= upper; n += d)
            divisors[n-base].push_back(d);
    std::vector<Anchor> result;
    for (int a = first_anchor; a <= max_anchor; ++a) {
        const int q = prev[(upper-3)/(a+1)];
        const int first = upper-q-2;
        if (q < 2 || first > lower-2 || Integer(a)*q >= first) continue;
        Anchor t{a, std::vector<Integer>(a)};
        for (int n = first; n <= lower-2; ++n) {
            const auto& ds = divisors[n-base];
            const auto it = std::upper_bound(ds.begin(),ds.end(),a);
            const int d = it == ds.begin() ? 1 : it[-1];
            const Integer cap = std::min(Integer(a)*q*q-n, (Integer(a)*n-1)/d-n);
            const int residue = mod(-n,a);
            t.cap[residue] = std::max(t.cap[residue],cap);
            t.maximum = std::max(t.maximum,cap);
        }
        if (t.maximum > Integer(near_ratio(lower)-1)*lower) result.push_back(std::move(t));
    }
    return result;
}

std::vector<Word> make_masks(const Residues& r, int stride, Integer limit) {
    std::vector<Word> table(r.period);
    for (int start = 0; start < r.period; ++start) {
        int x = start;
        Word mask = 0;
        for (int k = 0; k < 64; ++k) {
            if (r.anchor->cap[3*x % r.anchor->size] < limit) mask |= Word(1) << k;
            x = (x + stride) % r.period;
        }
        table[start] = mask;
    }
    return table;
}

// On singleton target rows the five edge types outside the private cross
// edges may share between one and five background colors. If either selected
// anchor side has size at most one, at most h+b colors occur (a<=b).
struct Rectangle {
    int target;
    std::vector<std::vector<int>> divisors;

    explicit Rectangle(int m) : target(m), divisors(9) {
        if (m == 0) return;
        for (int h=1; h<=8; ++h) {
            const int n=m-h;
            for (int d=1; d<=n/d; ++d) {
                if (n%d != 0) continue;
                divisors[h].push_back(d);
                if (d != n/d) divisors[h].push_back(n/d);
            }
            std::sort(divisors[h].begin(),divisors[h].end());
        }
    }

    mutable std::map<Integer,std::vector<int>> saved_divisors;
    const std::vector<int>& divisors_for(Integer n) const {
        auto [where,fresh]=saved_divisors.try_emplace(n);
        auto &ds=where->second;
        if(fresh) {
            for(Integer d=1;d<=n/d;++d)if(n%d==0) {
                ds.push_back(static_cast<int>(d));
                if(d!=n/d)ds.push_back(static_cast<int>(n/d));
            }
            std::sort(ds.begin(),ds.end());
        }
        return ds;
    }

    bool covers(Integer gap) const {
        if (target==0) return false;
        for (int h=1; h<=5; ++h) {
            const int n=target-h;
            const Integer total=n+gap;
            for (Integer a=2; a<=total/a; ++a) {
                if (total%a) continue;
                const Integer b=total/a;
                if (b+h>=target) continue;
                const auto &ds=divisors[h];
                const int d=*std::prev(std::upper_bound(ds.begin(),ds.end(),a));
                if (d*b<n) return true;
            }
        }
        // One additional vertex can contribute one, two or three new colors.
        // The vertex may be absent. Both products must then be excluded.
        for (int full=2; full<=8; ++full) {
            const Integer total=target-full+gap;
            for (Integer a=2; a<=total/a; ++a) {
                if (total%a) continue;
                const Integer b=total/a;
                if (b+full>=target) continue;
                const auto excludes=[&](int offset) {
                    const auto &ds=divisors[offset];
                    const int d=*std::prev(std::upper_bound(ds.begin(),ds.end(),a));
                    return d*b<target-offset;
                };
                if (!excludes(full)) continue;
                for (int base=std::max(1,full-3); base<=std::min(5,full-1); ++base)
                    if(excludes(base)) return true;
            }
        }
        // Auxiliary vertices have private edges to both primary classes.
        // A selected t gives (x+t)(y+t) = m - F(t) + t*t.
        for (int k=1;k<=6;++k) for (int base=1;base<=5;++base)
          for (int tail=0;tail<=1;++tail) for (int internal=0;internal<=2;++internal) {
            if (k<2 && internal) continue;
            auto offset=[&](int t) {
                return base+tail*t+(internal==0?0:internal==1?(t>=2):t*(t-1)/2);
            };
            const int H=offset(k);
            const Integer N=target+gap-H+k*k;
            for (const int A : divisors_for(N)) {
                const Integer B=N/A;
                if(A>B)break;
                const int a=A-k;
                const Integer b=B-k;
                if(a<2 || (k+1)*b+k+H>=target)continue;
                bool safe=true;
                for (int t=0;t<=k && safe;++t) {
                    const Integer n=target-offset(t)+t*t;
                    const auto &ds=divisors_for(n);
                    const Integer lower=std::max<Integer>(2+t,(n+b+t-1)/(b+t));
                    const Integer upper=std::min<Integer>(a+t,n/(2+t));
                    const auto it=std::lower_bound(ds.begin(),ds.end(),lower);
                    safe=it==ds.end() || *it>upper;
                }
                if(safe) return true;
            }
        }
        return false;
    }
};

bool cover_band(const std::vector<Anchor>& anchors, Integer low, Integer high,
                Counts& counts, Integer& failure, const Rectangle& rectangle) {
    const Integer first = low/3+1, last = high/3;
    if (first > last) { ++counts.bands; return true; }
    std::vector<Residues> rows;
    std::vector<const Anchor*> active;
    for (const auto& t : anchors) {
        if (t.maximum < 3*first) continue;
        active.push_back(&t);
        const int p = t.size / std::gcd(3,t.size);
        Residues r{&t,p,{},{}};
        for (int h = 0; h < p; ++h)
            if (t.cap[3*h%t.size] < high) r.missing.push_back(h);
        if (r.missing.empty()) { counts.by_period += last-first+1; ++counts.bands; return true; }
        if (r.missing.size() < static_cast<unsigned>(p)) rows.push_back(std::move(r));
    }
    auto dense = [](const Residues& u,const Residues& v) {
        const Integer a = Integer(u.missing.size())*v.period, b = Integer(v.missing.size())*u.period;
        return a != b ? a < b : u.period < v.period;
    };
    std::sort(rows.begin(),rows.end(),dense);
    auto second = rows.end();
    if (!rows.empty()) {
        second = std::find_if(rows.begin()+1,rows.end(),[&](const auto& s) {
            return std::gcd(rows.front().period,s.period)==1;
        });
    }
    if (second == rows.end()) {
        for (Integer h = first; h <= last; ++h) {
            const Integer gap = 3*h;
            if (std::none_of(active.begin(),active.end(),[&](const Anchor* a) {
                    return a->cap[gap%a->size] >= gap;
                }) && !rectangle.covers(gap)) {
                failure = gap;
                return false;
            }
            ++counts.by_individual;
        }
        ++counts.bands;
        return true;
    }
    std::iter_swap(rows.begin()+1,second);
    std::sort(rows.begin()+2,rows.end(),dense);
    const int p = rows[0].period, q = rows[1].period, product=p*q;
    int inv=1;
    while(inv<q && Integer(p)*inv%q!=1) ++inv;
    if(inv==q) throw std::runtime_error("CRT inverse missing");
    // These extra rows only accelerate the exact final test; selecting any
    // number of them leaves the result unchanged.
    const int take=std::min<int>(rows.size(),20);
    for (int i=2;i<take;++i) rows[i].masks=make_masks(rows[i],product,high);
    std::sort(active.begin(),active.end(),[](auto a,auto b){return a->maximum>b->maximum;});
    Integer unresolved=0,individual=0;
    for(int x:rows[0].missing) for(int y:rows[1].missing) {
        const int crt=x+p*mod(Integer(y-x)*inv,q);
        const Integer begin=first+mod(crt-first,product);
        if(begin>last) continue;
        const Integer size=(last-begin)/product+1;
        unresolved+=size;
        for(Integer k=0;k<size;k+=64) {
            const int width=static_cast<int>(std::min<Integer>(64,size-k));
            Word mask=width==64?~Word(0):(Word(1)<<width)-1;
            const Integer h=begin+k*product;
            for(int i=2;i<take && mask;++i) mask&=rows[i].masks[h%rows[i].period];
            while(mask) {
                const Integer gap=3*(h+Integer(std::countr_zero(mask))*product);
                ++individual;
                const bool covered=std::any_of(active.begin(),active.end(),[&](auto a) {
                    return a->cap[gap%a->size]>=gap;
                });
                if(!covered && !rectangle.covers(gap)){failure=gap;return false;}
                mask&=mask-1;
            }
        }
    }
    counts.by_period += (last-first+1)-unresolved;
    counts.by_word += unresolved-individual;
    counts.by_individual += individual;
    ++counts.bands;
    return true;
}

int main(int argc,char** argv) {
    if(argc!=5) return 2;
    const int top=std::stoi(argv[1]), bottom=std::stoi(argv[2]), width=std::stoi(argv[3]);
    const int amax=std::stoi(argv[4]);
    if(bottom<1565 || top<bottom || top>6000000 || width<2 || amax<2 || amax>3500) return 2;
    const auto prev=preceding_primes(top/(std::max(2,near_ratio(bottom)/2)+1)+1);
    std::cout<<"upper,lower,near_ratio,bands,covered_by_period,covered_by_words,checked_individually\n";
    for(int upper=top;upper>=bottom;) {
        int lower=std::max(bottom,upper-upper/width);
        for(;;) {
            const auto anchors=build_anchors(lower,upper,amax,prev);
            const int ratio=near_ratio(lower);
            const Integer low=Integer(ratio-1)*lower,high=Integer(511)*upper;
            const Integer step=(high-low+9)/10;
            Counts c; Integer failure=0;
            const Rectangle rectangle(lower==upper ? lower : 0);
            bool success=true;
            for(Integer l=low;l<high;l+=step)
                if(!cover_band(anchors,l,std::min(high,l+step),c,failure,rectangle)){success=false;break;}
            if(success) {
                if(c.by_period+c.by_word+c.by_individual!=high/3-low/3 || c.bands!=10)
                    throw std::runtime_error("gap partition has incorrect cardinality");
                std::cout<<upper<<','<<lower<<','<<ratio<<','<<c.bands<<','<<c.by_period<<','
                         <<c.by_word<<','<<c.by_individual<<'\n';
                upper=lower-1;break;
            }
            if(lower==upper) {
                std::cerr<<"No divisor certificate at m="<<upper<<", gap="<<failure<<'\n';
                return 1;
            }
            lower += (upper-lower+1)/2;
        }
    }
    return 0;
}
