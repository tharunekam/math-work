// Exhaust all disjoint intervals with later start below the argument and reduced center denominator bounded.
// Each direction is parameterized by m,k and p,q. Check exact prime-power containment both ways.
#include <algorithm>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <vector>

using Count = unsigned long long;

bool divides_interval(int a, int b, int k, const std::vector<int> &spf) {
    for (int t=a+1; t<=a+k; ++t) {
        int left=t;
        while (left>1) {
            const int p=spf[left];
            int e=1;
            do {
                left/=p;
                e*=p;
            } while (left%p==0);
            if ((b+k)/e==b/e) return false;
        }
    }
    return true;
}

int main(int argc,char **argv) {
    if (argc!=3) return 1;
    const int bound=std::atoi(argv[1]), qmax=std::atoi(argv[2]);
    if (bound<2 || bound>50000000 || qmax<1 || qmax>100) return 2;
    const int top=2*bound;
    std::vector<int> spf(top+1);
    for (int p=2; p<=top; ++p) {
        if (spf[p]) continue;
        spf[p]=p;
        if (p<=top/p) {
            for (int j=p*p;j<=top;j+=p) if (!spf[j]) spf[j]=p;
        }
    }
    int next=bound;
    while (next<=top && spf[next]!=next) ++next;
    if (next>top) return 3;
    std::vector<Count> pairs(qmax+1), misses_right(qmax+1),misses_left(qmax+1),hits(qmax+1);
    Count mk=0;
    int maxk=0;
    for (int m=bound-1; m>=1; --m) {
        const int last=std::min(m,next-m-1);
        maxk=std::max(maxk,last);
        for (int k=1;k<=last;++k) {
            ++mk;
            const int Y=2*m+k+1;
            for (int q=1;q<=qmax;++q) {
                for (int p=q+1;p<3*q;++p) {
                    if (std::gcd(p,q)!=1 || Y%p || (Y/p*q-k-1)%2) continue;
                    const int n=(Y/p*q-k-1)/2;
                    if (n<0 || n+k>m) continue;
                    ++pairs[q];
                    if (!divides_interval(m,n,k,spf)) {++misses_right[q]; continue;}
                    if (!divides_interval(n,m,k,spf)) {++misses_left[q]; continue;}
                    ++hits[q];
                    std::cout<<"HIT "<<k<<" "<<n<<" "<<m<<" "<<p<<" "<<q<<"\n";
                }
            }
        }
        if (spf[m]==m) next=m;
    }
    std::cout<<"starts_below "<<bound<<"\nqmax "<<qmax<<"\nprime_free_m_k "<<mk<<"\nmax_k "<<maxk<<"\n";
    for (int q=1;q<=qmax;++q) {
        if (pairs[q]!=misses_right[q]+misses_left[q]+hits[q]) return 4;
        std::cout<<q<<" "<<pairs[q]<<" "<<misses_right[q]<<" "<<misses_left[q]<<" "<<hits[q]<<"\n";
    }
}
