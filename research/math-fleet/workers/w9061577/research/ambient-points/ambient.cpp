// Include the existing certified CRT, cube-root and exact-square components.
// Run this from the worker tree without changing its existing scanner.
#define main w77_existing_odd_scanner_main
#include "../../search/band.cpp"
#undef main
#include <set>

namespace {
using Point = std::array<i64,3>;

i64 upper_coordinate(i128 rhs) {
    return rhs >= 0 ? static_cast<i64>(floorCubic(rhs))
                    : -1 - static_cast<i64>(floorCubic(-rhs-1));
}

std::vector<unsigned> smallest_factors(unsigned limit) {
    std::vector<unsigned> smallest(limit+1);
    for(unsigned p=2;static_cast<u64>(p)*p<=limit;++p) {
        if(smallest[p]) continue;
        for(u64 n=static_cast<u64>(p)*p;n<=limit;n+=p)
            if(!smallest[n]) smallest[n]=p;
    }
    return smallest;
}

Roots residue_roots(Search& sieve, unsigned index, const std::vector<unsigned>& smallest) {
    Roots combined{0};
    u64 modulus=1;
    while(index>1) {
        const unsigned p=smallest[index] ? smallest[index] : index;
        u64 pk=1;
        do { index/=p; pk*=p; } while(index%p==0);
        Roots lifted;
        const Roots& local=pk==p ? sieve.base(p) : (lifted=sieve.lift({p,pk}));
        if(local.empty()) return {};
        const u64 iv=inverse(modulus%pk,pk);
        Roots next;
        for(u64 a:combined) for(u64 b:local)
            next.push_back(a+modulus*mulmod(modulo(static_cast<i128>(b)-a,pk),iv,pk));
        modulus*=pk;
        combined.swap(next);
    }
    return combined;
}
}

int main(int argc,char** argv) {
    if(argc!=3 && argc!=5) {
        std::cerr<<"usage: ambient-points n max_abs_coordinate [min_unsigned_pair_index max_unsigned_pair_index]\n";
        return 2;
    }
    const u64 n=std::stoull(argv[1]),height=std::stoull(argv[2]);
    const u64 first=argc==5?std::stoull(argv[3]):1, last=argc==5?std::stoull(argv[4]):height;
    if(n>100000000||!height||height>100000000||first<1||first>last||last>height) return 2;
    const i128 target=24*static_cast<i128>(n);
    const i64 root=upper_coordinate(target);
    if(oddCubic(root)==target) {
        std::cerr<<"nonempty zero-pair-sum family; this run requires a target without an integer cubic root\n";
        return 2;
    }
    Search sieve(n,last,0,height,false);
    const auto smallest=smallest_factors(static_cast<unsigned>(last));
    u64 with_roots=0,candidates=0,exact=0;
    std::set<Point> found;
    for(u64 s=first;s<=last;++s) {
        if((s%65536)==0 && sieve.cache.size()>1000000) sieve.cache.clear();
        const Roots roots=residue_roots(sieve,static_cast<unsigned>(s),smallest);
        if(roots.empty()) continue;
        ++with_roots;
        for(i64 sign:{-1,1}) {
            const i64 j=sign*static_cast<i64>(s);
            const i128 J=j,H=height,rmax=height-s;
            const i128 center=target-2*J*(J*J-1);
            const i128 end=center-6*J*rmax*rmax;
            const i64 low=std::max(-static_cast<i64>(H),upper_coordinate(std::min(center,end)-1)+1);
            const i64 high=std::min(static_cast<i64>(H),upper_coordinate(std::max(center,end)));
            if(low>high) continue;
            Search::MaskPointers masks;
            Search::WheelPointers wheels;
            sieve.bindMasks(j,masks);
            sieve.bindWheel(j,sign<0?1U:0U,wheels);
            auto check=[&](i64 z) {
                ++exact;
                const i128 numerator=center-oddCubic(z),denominator=6*J;
                if(numerator%denominator) return;
                const i128 delta=numerator/denominator;
                if(delta<0||delta>rmax*rmax) return;
                const i64 r=static_cast<i64>(isqrt(static_cast<u128>(delta)));
                if(static_cast<i128>(r)*r!=delta) return;
                Point point{j+r,j-r,z};
                if(oddCubic(point[0])+oddCubic(point[1])+oddCubic(point[2])!=target)
                    throw std::runtime_error("affine recovery failed");
                std::sort(point.begin(),point.end());
                if(found.insert(point).second)
                    std::cout<<"point "<<point[0]<<" "<<point[1]<<" "<<point[2]<<" all_odd="
                             <<(point[0]%2!=0&&point[1]%2!=0&&point[2]%2!=0)<<"\n"<<std::flush;
            };
            for(u64 root_class:roots) {
                i64 z=low+static_cast<i64>(modulo(static_cast<i128>(root_class)-low,s));
                const i64 step=static_cast<i64>(s);
                for(;z<=high-63*step;z+=64*step) {
                    candidates+=64;
                    u64 keep=sieve.wheelBits(z,wheels);
                    while(keep) {
                        const i64 current=z+static_cast<i64>(__builtin_ctzll(keep))*step;
                        if(sieve.passes<Search::wheelPrimes>(current,masks)) check(current);
                        keep&=keep-1;
                    }
                }
                for(;z<=high;z+=step) {
                    ++candidates;
                    if(sieve.passes(z,masks)) check(z);
                }
            }
        }
    }
    std::cout<<"completed n="<<n<<" height="<<height<<" unsigned_j="<<first<<".."<<last
             <<" with_roots="<<with_roots<<" candidates="<<candidates<<" exact="<<exact
             <<" distinct_points="<<found.size()<<"\n";
}
