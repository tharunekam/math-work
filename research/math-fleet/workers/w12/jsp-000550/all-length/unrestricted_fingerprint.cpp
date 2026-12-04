// Independent exact implication: equal interval LCMs have equal sum of all occupied prime-power
// weights modulo 2^64. Zero disjoint fingerprint matches rules out every disjoint LCM equality.
#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <vector>

using Word=std::uint64_t;

Word weight(Word v) {
    v+=UINT64_C(0x9e3779b97f4a7c15);
    v=(v^(v>>30))*UINT64_C(0xbf58476d1ce4e5b9);
    v=(v^(v>>27))*UINT64_C(0x94d049bb133111eb);
    return v^(v>>31);
}

struct Later {
    std::vector<Word> keys;
    std::vector<int> last;
    size_t mask;
    explicit Later(size_t count) {
        size_t cap=2;
        while (cap<count+count/2+1) cap*=2;
        mask=cap-1;
        keys.resize(cap);
        last.resize(cap);
    }
    size_t slot(Word value) const {
        size_t i=value&mask;
        while (last[i] && keys[i]!=value) i=(i+1)&mask;
        return i;
    }
    void add(Word value,int m) {
        const size_t i=slot(value);
        keys[i]=value;
        last[i]=m;
    }
    int latest(Word value) const {
        return last[slot(value)];
    }
};

int main(int argc,char **argv) {
    if (argc!=2) return 1;
    const int B=std::atoi(argv[1]);
    if (B<2 || B>10000000) return 2;
    const int ceiling=B+10000;
    std::vector<bool> prime(ceiling+1,true);
    prime[0]=prime[1]=false;
    for (int p=2;p<=ceiling/p;++p) if (prime[p])
        for (int t=p*p;t<=ceiling;t+=p) prime[t]=false;
    int next=B;
    while (next<=ceiling && !prime[next]) ++next;
    if (next>ceiling) return 3;
    std::vector<int> no_prime(B);
    for (int m=B-1;m>=1;--m) {
        no_prime[m]=std::min(m,next-m-1);
        if (prime[m]) next=m;
    }
    const int maxk=*std::max_element(no_prime.begin(),no_prime.end());
    if (maxk>9000) return 4;
    const int end=B+maxk;
    std::vector<Word> term(end+1),sums(B);
    std::vector<bool> power(maxk+1,false);
    for (int p=2;p<=end;++p) {
        if (!prime[p]) continue;
        for (int a=p;;) {
            const Word v=weight(a);
            for (int t=a;t<=end;t+=a) term[t]+=v;
            if (a<=maxk) power[a]=true;
            if (a>end/p) break;
            a*=p;
        }
    }
    std::vector<int> later_count(maxk+1);
    for (int x:no_prime) ++later_count[x];
    for (int k=maxk-1;k>=0;--k) later_count[k]+=later_count[k+1];
    Word comparisons=0, stored=0, matches=0;
    for (int k=2;k<=maxk;++k) {
        if (power[k]) {
            const Word v=weight(k);
            for (int t=k;t<=end;t+=k) term[t]-=v;
        }
        Later table(later_count[k]);
        Word sum=std::accumulate(term.begin()+1,term.begin()+k+1,Word(0));
        for (int m=0;m<B;++m) {
            sums[m]=sum;
            if (no_prime[m]>=k) {
                table.add(sum,m);
                ++stored;
            }
            sum+=term[m+k+1]-term[m+1];
        }
        for (int n=0;n+k<B;++n) {
            ++comparisons;
            const int m=table.latest(sums[n]);
            if (m>=n+k) {
                if (matches<10) std::cout<<"MATCH "<<k<<" "<<n<<" "<<m<<"\n";
                ++matches;
            }
        }
    }
    std::cout<<"later_start_below "<<B<<"\nmax_k "<<maxk<<"\nsingleton_immediate "<<later_count[1]
             <<"\nlater_hashes_stored "<<stored<<"\nother_start_lookups "<<comparisons
             <<"\ndisjoint_fingerprint_matches "<<matches<<"\n";
}
