// Block sieve of prime gaps for q=7. Analytic upper bounds m<C_p*k are read on stdin.
#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <vector>

using Wide=std::int64_t;
using Count=std::uint64_t;

struct Row {
    int p;
    Wide bound;
    Count pairs=0,prime_mismatch=0,power_mismatch=0,hits=0;
};

struct Search {
    int top,kmin;
    std::vector<Row> rows;
    std::vector<int> primes,test_primes;
    Count gaps=0,possible_mk=0;
    int largest_gap=0;

    bool interval_divides(int start,int other,int k) const {
        for (int t=start+1;t<=start+k;++t) {
            int rest=t;
            for (int s:primes) {
                if (s>rest/s) break;
                if (rest%s) continue;
                int power=1;
                do {rest/=s; power*=s;} while (rest%s==0);
                if ((other+k)/power==other/power) return false;
            }
            if (rest>1 && (other+k)/rest==other/rest) return false;
        }
        return true;
    }

    void gap(int lo,int hi) {
        ++gaps;
        largest_gap=std::max(largest_gap,hi-lo);
        if (hi-lo<=kmin) return;
        const int maxm=std::min(top-1,hi-kmin-1);
        for (int m=lo;m<=maxm;++m) {
            const int kmax=std::min(m,hi-m-1);
            for (int k=kmin;k<=kmax;++k) {
                ++possible_mk;
                const int Y=2*m+k+1;
                for (auto &r:rows) {
                    if (m>=r.bound*k || Y%r.p) continue;
                    const int X=Y/r.p*7;
                    if ((X-k-1)%2) continue;
                    const int n=(X-k-1)/2;
                    if (n<0 || n+k>m) continue;
                    ++r.pairs;
                    bool mismatch=false;
                    for (int s:test_primes) {
                        if (((m+k)/s>m/s)!=((n+k)/s>n/s)) {mismatch=true; break;}
                    }
                    if (mismatch) {++r.prime_mismatch; continue;}
                    if (!interval_divides(m,n,k) || !interval_divides(n,m,k)) {
                        ++r.power_mismatch;
                        continue;
                    }
                    ++r.hits;
                    std::cout<<"HIT "<<k<<" "<<n<<" "<<m<<" "<<r.p<<" 7\n";
                }
            }
        }
    }

    void run() {
        // Extra segment supplies the prime strictly after the last start.
        constexpr int segment=1<<20;
        const int ceiling=top+segment;
        for (int i=2;i<=ceiling/i;++i) {
            bool prime=true;
            for (int s:primes) {
                if (s>i/s) break;
                if (i%s==0) {prime=false; break;}
            }
            if (prime) primes.push_back(i);
        }
        for (int s:primes) if (s>=101 && s<=2000) test_primes.push_back(s);
        std::sort(test_primes.begin(),test_primes.end(),[](int a,int b){return std::abs(a-310)<std::abs(b-310);});
        int previous=2;
        for (int base=3;base<ceiling;base+=segment) {
            const int end=std::min(ceiling,base+segment);
            std::vector<unsigned char> sieve(end-base,1);
            for (int s:primes) {
                if (Wide(s)*s>=end) break;
                const int start=std::max(s*s,((base+s-1)/s)*s);
                for (int j=start;j<end;j+=s) sieve[j-base]=0;
            }
            for (int i=base;i<end;++i) if (sieve[i-base]) {
                gap(previous,i);
                if (i>=top) return;
                previous=i;
            }
        }
        std::cerr<<"No terminal prime found\n";
        std::exit(3);
    }
};

int main(int argc,char **argv) {
    if (argc!=3) return 1;
    Search search;
    search.top=std::atoi(argv[1]);
    search.kmin=std::atoi(argv[2]);
    if (search.top<=3 || search.top>500000000 || search.kmin<2) return 2;
    int p;
    Wide C;
    while (std::cin>>p>>C) {
        if (p<=7 || p>=21 || std::gcd(p,7)>1 || C<=0) return 2;
        search.rows.push_back({p,C});
    }
    search.run();
    std::cout<<"prime_gaps "<<search.gaps<<"\nmax_gap "<<search.largest_gap<<"\nprime_free_m_k "<<search.possible_mk<<"\n";
    for (auto &r:search.rows) {
        if (r.pairs!=r.prime_mismatch+r.power_mismatch+r.hits) return 4;
        std::cout<<r.p<<" "<<r.bound<<" "<<r.pairs<<" "<<r.prime_mismatch<<" "<<r.power_mismatch<<" "<<r.hits<<"\n";
    }
}
