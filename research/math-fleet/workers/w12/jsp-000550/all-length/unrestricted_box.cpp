// Exact all-length, all-slope finite-box search using prime-free blocks and two prime powers.
// No probability, hashing, coefficient estimate, or assumption about the ratio of the centers.
#include <algorithm>
#include <array>
#include <cstdlib>
#include <iostream>
#include <vector>

using Count=unsigned long long;
struct Power { int prime=0, value=1; };

struct Box {
    std::vector<int> spf;
    Count positive_mk=0,prime_free_mk=0,singleton_cases=0,large_power_cases=0;
    Count first_power_multiples=0,second_power_windows=0,third_power_pass=0;
    Count missing_right=0,missing_left=0,hits=0;
    int maxk=0;

    explicit Box(int bound): spf(2*bound+1) {
        const int top=int(spf.size())-1;
        for (int p=2;p<=top;++p) {
            if (spf[p]) continue;
            spf[p]=p;
            if (p<=top/p) for (int j=p*p;j<=top;j+=p) if (!spf[j]) spf[j]=p;
        }
    }
    void add_factor(std::array<Power,3> &top, int p, int power) {
        if (power<=top.back().value) return;
        // top contains unique primes. Retain only their largest seen powers.
        int index=2;
        for (int i=0;i<3;++i) if (top[i].prime==p) {index=i; break;}
        if (power<=top[index].value) return;
        top[index]={p,power};
        while (index && top[index].value>top[index-1].value) {
            std::swap(top[index],top[index-1]);
            --index;
        }
    }
    bool divides(int a,int b,int k) const {
        for (int t=a+1;t<=a+k;++t) {
            int rest=t;
            while (rest>1) {
                const int p=spf[rest];
                int power=1;
                do {rest/=p; power*=p;} while (rest%p==0);
                if ((b+k)/power==b/power) return false;
            }
        }
        return true;
    }
    void candidate(int n,int m,int k,int w) {
        if ((n+k)/w==n/w) return;
        ++third_power_pass;
        if (!divides(m,n,k)) {++missing_right; return;}
        if (!divides(n,m,k)) {++missing_left; return;}
        ++hits;
        std::cout<<"HIT "<<k<<" "<<n<<" "<<m<<"\n";
    }
    void earlier(int m,int k,const std::array<Power,3> &top) {
        const int u=top[0].value, v=top[1].value, w=top[2].value;
        if (u>m) {++large_power_cases; return;}
        if (u<=k) {
            for (int n=0;n<=m-k;++n) candidate(n,m,k,w);
            return;
        }
        // u>k: the intervals of starts containing different multiples are disjoint.
        for (int a=u;a<=m;a+=u) {
            ++first_power_multiples;
            const int low=std::max(0,a-k),high=std::min(m-k,a-1);
            if (v<=k) {
                for (int n=low;n<=high;++n) candidate(n,m,k,w);
                continue;
            }
            // An earlier interval with start in [low,high] must contain a multiple
            // b of v in [low+1,high+k]. Since v>k these sets of starts are disjoint.
            for (int b=(low/v+1)*v;b<=high+k;b+=v) {
                ++second_power_windows;
                const int l=std::max(low,b-k),h=std::min(high,b-1);
                for (int n=l;n<=h;++n) candidate(n,m,k,w);
            }
        }
    }
    void run(int bound) {
        int next=bound;
        while (next<int(spf.size()) && spf[next]!=next) ++next;
        if (next==int(spf.size())) std::exit(3);
        for (int m=bound-1;m>=1;--m) {
            positive_mk+=m;
            const int last=std::min(m,next-m-1);
            maxk=std::max(maxk,last);
            std::array<Power,3> top{};
            for (int k=1;k<=last;++k) {
                ++prime_free_mk;
                int rest=m+k;
                while (rest>1) {
                    const int p=spf[rest];
                    int power=1;
                    do {rest/=p; power*=p;} while (rest%p==0);
                    add_factor(top,p,power);
                }
                if (k==1) {++singleton_cases; continue;}
                earlier(m,k,top);
            }
            if (spf[m]==m) next=m;
        }
    }
};

int main(int argc,char **argv) {
    if (argc!=2) return 1;
    const int bound=std::atoi(argv[1]);
    if (bound<2 || bound>50000000) return 2;
    Box box(bound);
    box.run(bound);
    if (box.third_power_pass!=box.missing_right+box.missing_left+box.hits) return 4;
    std::cout<<"later_start_below "<<bound<<"\nall_m_k "<<box.positive_mk
             <<"\nprime_free_m_k "<<box.prime_free_mk<<"\nmax_k "<<box.maxk
             <<"\nsingleton_cases "<<box.singleton_cases<<"\nlarge_power_cases "<<box.large_power_cases
             <<"\nfirst_power_multiples "<<box.first_power_multiples
             <<"\nsecond_power_windows "<<box.second_power_windows
             <<"\nthird_power_pass "<<box.third_power_pass
             <<"\nmissing_right_divisibility "<<box.missing_right
             <<"\nmissing_left_divisibility "<<box.missing_left<<"\nhits "<<box.hits<<"\n";
}
