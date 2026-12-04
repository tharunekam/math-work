#include <algorithm>
#include <array>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <vector>
#include <string>
#include <gmpxx.h>
using u64 = std::uint64_t;
using I = __int128_t;
using UI = __uint128_t;

static u64 isqrt128(UI n) {
    u64 r = static_cast<u64>(std::sqrt(static_cast<long double>(n)));
    while (UI(r)*r > n) --r;
    while (UI(r+1)*(r+1) <= n) ++r;
    return r;
}
static std::string decimal(I v) {
    if (v < 0) return "-" + decimal(-v);
    if (!v) return "0";
    std::string s;
    while (v) { s.push_back('0'+v%10); v/=10; }
    return {s.rbegin(),s.rend()};
}
struct Triple {
    u64 kernel;
    std::uint32_t squarePart, packed;
};
struct Counts {
    u64 buckets=0, joins=0, signedSections=0, positive=0, square=0, ints=0, result=0;
};

#include "mestre_rebase.hpp"

static u64 combine(u64 a, u64 b) {
    auto g=std::gcd(a,b);
    return (a/g)*(b/g);
}
static void check(const int a, const Triple& left, const Triple& right, Counts& count) {
    const u64 sf=left.kernel, S=sf*left.squarePart*right.squarePart;
    const int x[6]={int(left.packed>>16),int((left.packed>>8)&255),int(left.packed&255),
                     int(right.packed>>16),int((right.packed>>8)&255),int(right.packed&255)};
    I e[7]={1};
    for (int i=0;i<6;i++) for(int j=i+1;j>0;j--) e[j]+=x[i]*e[j-1];
    const I D=4*e[2]-e[1]*e[1], a3=I(a)*a*a, a6=a3*a3;
    count.joins++;
    for (int sign: {-1,1}) {
        const I V=sign*I(8)*S+8+4*a*e[1]+I(a)*a*D;
        const I K2=V*V-64*a6*e[6];
        count.signedSections++;
        if(useRebase) {
            I g3=16*a3*V+8*a6*(8*e[3]-e[1]*D);
            I g1=2*a3*D*V+64*a6*e[5];
            examineSplit(a,x,g3,g1,K2);continue;
        }
        if(K2<=0) continue;
        count.positive++;
        const auto residue=static_cast<unsigned>(K2 & 63);
        if(!((u64(0x202021202030213) >>residue)&1)) continue;
        auto k=isqrt128(K2);
        if(I(k)*k!=K2) continue;
        count.square++;
        const I B1num=2*a3*D*V+64*a6*e[5];
        const I B3num=16*a3*V+8*a6*(8*e[3]-e[1]*D);
        // a is chosen smallest, b,c strictly larger.
        if(B1num<=(3*I(a)+2)*K2 || B3num<=0 || B1num%K2 || B3num%(a*K2)) continue;
        const I bc=B3num/(a*K2), sum=B1num/K2-a;
        count.ints++;
        mpz_class sumZ(decimal(sum)), bcZ(decimal(bc)), delta=sumZ*sumZ-4*bcZ;
        if (delta<=0 || !mpz_perfect_square_p(delta.get_mpz_t())) continue;
        mpz_class h; mpz_sqrt(h.get_mpz_t(),delta.get_mpz_t());
        mpz_class b=(sumZ-h)/2, c=(sumZ+h)/2;
        if(b<=a || c<=b || b*c!=bcZ) continue;
        for (auto t:x) {
            mpz_class n=(mpz_class(a)*t+1)*(b*t+1)*(c*t+1);
            if(!mpz_perfect_square_p(n.get_mpz_t())) std::abort();
        }
        ++count.result;
        std::cout<<a<<" "<<b<<" "<<c;
        for (auto t:x) std::cout<<" "<<t;
        std::cout<<std::endl;
    }
}
int main(int argc,char**argv){
    if(argc!=4 && argc!=5) return 2;
    if(argc==5){ if(std::string(argv[4])!="rebase")return 2;useRebase=true;}
    int n=std::atoi(argv[1]), lo=std::atoi(argv[2]), hi=std::atoi(argv[3]);
    if(n<6||n>250||lo<1||lo>hi||hi>1000||hi*n>100000) return 2;
    // All six products fit 128 bits under (a*n+1)<=100001.  V grows on
    // this scale cubed and has ample room after squaring (less than 1e36).
    std::vector<int> spf(hi*n+2);
    for(int p=2;p<int(spf.size());++p) if(!spf[p])
        for(int k=p;k<int(spf.size());k+=p) if(!spf[k]) spf[k]=p;
    Counts all;
    auto t0=std::chrono::steady_clock::now();
    for(int a=lo;a<=hi;a++) {
        std::vector<u64> d(n+1);
        for(int x=1;x<=n;x++) {
            int v=a*x+1;
            d[x]=1;
            while(v>1) {
                int p=spf[v], parity=0; while(v%p==0){v/=p;parity^=1;}
                if(parity) d[x]*=p;
            }
        }
        std::vector<Triple> triples;
        triples.reserve(n*(n-1)*(n-2)/6);
        for(int i=1;i<=n;i++)for(int j=i+1;j<=n;j++) {
            auto ij=combine(d[i],d[j]);
            for(int k=j+1;k<=n;k++){
                auto sf=combine(ij,d[k]);
                u64 product=u64(a*i+1)*(a*j+1)*(a*k+1);
                u64 square=isqrt128(product/sf);
                triples.push_back({sf,std::uint32_t(square),std::uint32_t((i<<16)|(j<<8)|k)});
            }
        }
        std::sort(triples.begin(),triples.end(),[](const Triple &p,const Triple &q){
            if(p.kernel!=q.kernel) return p.kernel<q.kernel;
            return p.packed<q.packed;
        });
        for(size_t i=0;i<triples.size();) {
            size_t j=i+1; while(j<triples.size()&&triples[j].kernel==triples[i].kernel) ++j;
            if(j>i+1) {
                ++all.buckets;
                for(size_t h=i;h+1<j;++h){
                    auto minStart=((triples[h].packed&255)+1)<<16;
                    auto first=std::lower_bound(triples.begin()+h+1,triples.begin()+j,minStart,
                        [](const Triple& v,std::uint32_t start){return v.packed<start;});
                    for(auto m=first;m!=triples.begin()+j;++m) check(a,triples[h],*m,all);
                }
            }
            i=j;
        }
    }
    if(useRebase)std::cerr<<"nonsingular_full_split="<<projective.fullSplit<<" projective_charts="<<projective.charts
        <<" six_all_exterior="<<projective.outer<<" gcd_eligible="<<projective.gcdGate
        <<" over_origin_cap="<<projective.skippedBounds<<" origins="<<projective.origins
        <<" six_witness_normalizations="<<projective.sixes<<"\n";
    auto secs=std::chrono::duration<double>(std::chrono::steady_clock::now()-t0).count();
    std::cerr<<"n="<<n<<" a="<<lo<<".."<<hi<<" squareclass_buckets="<<all.buckets
        <<" sextuples="<<all.joins<<" signed_sections="<<all.signedSections
        <<" positive_K2="<<all.positive<<" square_positive_K2="<<all.square
        <<" integer_bc_sum_product_after_order="<<all.ints<<" exact_answers="<<all.result
        <<" seconds="<<secs<<"\n";
}
