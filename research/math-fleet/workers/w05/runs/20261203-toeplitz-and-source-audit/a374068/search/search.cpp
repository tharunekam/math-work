#include <algorithm>
#include <array>
#include <bit>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <iomanip>
#include <iostream>
#include <numeric>
#include <random>
#include <string>
#include <vector>
#include <gmpxx.h>

using cpp_int = mpz_class;
using std::uint64_t;
using u128 = __uint128_t;
constexpr auto prime = std::array{2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71};

template<int N> struct UInt {
    std::array<uint64_t,N> x{};
    void axpy(const UInt& a, unsigned m) {
        u128 carry = 0;
        for (int i=0; i<N; ++i) {
            u128 sum = u128(a.x[i])*m + x[i] + carry;
            x[i] = uint64_t(sum);
            carry = sum >> 64;
        }
    }
    cpp_int big() const {
        cpp_int r = 0;
        for(int i=N-1;i>=0;--i) r=(r<<64)+x[i];
        return r;
    }
};

template<> struct UInt<1> {
    std::array<uint64_t,1> x{};
    void axpy(const UInt& a, unsigned m) { x[0]+=a.x[0]*m; }
    cpp_int big() const {return x[0];}
};

template<int N> class Engine {
    int n;
    std::vector<UInt<N>> dp;
    std::vector<unsigned char> row;
public:
    Engine(int n):n(n),dp(1u<<n),row(1u<<n) {
        dp[0].x[0]=1;
        for (unsigned mask=1;mask<dp.size();++mask) row[mask]=std::popcount(mask)-1;
    }
    cpp_int permanent(const std::vector<int>& d) {
        int matrix[21][21]={};
        for(int i=0;i<n;++i)
            for(int j=0;j<n;++j)
                if(i!=j) matrix[i][j]=d[std::abs(i-j)-1];
        for(unsigned mask=1;mask<dp.size();++mask) {
            int i=row[mask];
            UInt<N> total{};
            for(unsigned bits=mask & ~(1u<<i);bits;bits&=bits-1) {
                unsigned bit=bits&-bits;
                total.axpy(dp[mask^bit],matrix[i][std::countr_zero(bit)]);
            }
            dp[mask]=total;
        }
        return dp.back().big();
    }
};

template<int N> void search(int n, const std::string& kind, int trials) {
    auto begin=std::chrono::steady_clock::now();
    Engine<N> e(n);
    std::vector<int> base(prime.begin(),prime.begin()+n-1);
    std::vector<int> x=base, best_order;
    cpp_int canon=e.permanent(base), best=-1;
    uint64_t equal=0,less=0,count=0;
    auto check=[&] {
        cpp_int p=e.permanent(x);
        ++count;
        if(p==canon) ++equal;
        if(p<canon) {
            ++less;
            std::cout<<"WITNESS n="<<n<<" canonical="<<canon<<" alternative="<<p<<" order=";
            for(auto t:x) std::cout<<t<<",";
            std::cout<<std::endl;
        }
        if(x!=base && (best<0 || p<best)) {best=p;best_order=x;}
    };
    if(kind=="all") {
        do {check();} while(std::next_permutation(x.begin(),x.end()));
    } else if(kind=="swaps") {
        for(int i=0;i<n-1;i++) for(int j=i+1;j<n-1;j++){
            std::swap(x[i],x[j]);check();std::swap(x[i],x[j]);
        }
    } else if(kind=="cycles") {
        for(int i=0;i<n-1;i++) for(int j=i+1;j<n-1;j++) for(int k=j+1;k<n-1;k++){
            std::swap(x[i],x[j]);std::swap(x[j],x[k]);check();
            std::swap(x[i],x[j]);std::swap(x[k],x[j]);check();
            x=base;
        }
    } else if(kind=="near") {
        std::mt19937_64 rng(374068ull*23+n);
        std::uniform_int_distribution<int> pos(0,n-3);
        for(int j=0;j<trials;j++){
            x=base;
            int swaps=2+rng()%12;
            for(int s=0;s<swaps;s++) {
                int i=pos(rng);
                std::swap(x[i],x[i+1]);
            }
            if(x!=base) check();
        }
    } else { std::cerr<<"unknown search kind\n";std::exit(2);}
    std::cout<<"n="<<n<<" mode="<<kind<<" checked="<<count<<" equals="<<equal<<" strict_smaller="<<less
             <<" base="<<canon;
    if(best>=0) {
        std::cout<<" best_other="<<best<<" min_gap="<<(best-canon)<<" best_order=";
        for(auto t:best_order) std::cout<<t<<",";
    }
    std::cout<<" integer_bits="<<N*64<<" seconds="<<std::fixed<<std::setprecision(3)
             <<std::chrono::duration<double>(std::chrono::steady_clock::now()-begin).count()<<std::endl;
}

int main(int argc,char** argv) {
    if(argc<4||argc>5) return 2;
    int lo=std::stoi(argv[2]),hi=std::stoi(argv[3]), trials=argc==5?std::stoi(argv[4]):0;
    if(lo<2||hi>21||hi<lo) return 2;
    for(int n=lo;n<=hi;++n) {
        cpp_int bound=1;
        for(int i=1;i<=n;++i) bound*=i*prime[n-2];
        if(bound<(cpp_int(1)<<64)) search<1>(n,argv[1],trials);
        else if(bound<(cpp_int(1)<<128)) search<2>(n,argv[1],trials);
        else if(bound<(cpp_int(1)<<192)) search<3>(n,argv[1],trials);
        else {std::cerr<<"unimplemented integer width\n";return 2;}
    }
    return 0;
}
