// Exact B3 cubic-deadline tree search. Split at the first two positive terms.
// The strict mode exhausts every row under a rational threshold. The witness
// mode stops at the first row meeting the inclusive threshold.
#include <algorithm>
#include <array>
#include <atomic>
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>
#include <omp.h>

using Word = std::uint64_t;
constexpr int maxDepth = 20, maxCap = 4000;
struct Search {
    int n, cap[maxDepth], second, third, row[maxDepth]{};
    int pairs[maxDepth * (maxDepth + 1) / 2]{};
    Word triples[(3*maxCap)/64+3]{1};
    std::array<Word,maxDepth+1> counts{};
    bool first, optimize;
    int bestP=1,bestQ=0;
    std::array<int,maxDepth> bestRow{};
    std::atomic<bool> *found;

    bool occupied(int t) const { return (triples[t/64] >> (t%64)) & 1; }
    void toggle(int t) { triples[t/64] ^= Word(1) << (t%64); }

    void visit(int k) {
        ++counts[k];
        if (k == n) {
            if (optimize) {
                int p=0,q=1;
                for(int i=0;i<n;++i) {
                    int d=(i+1)*(i+1)*(i+1);
                    if(row[i]*q>p*d) {p=row[i];q=d;}
                }
                if(bestQ==0 || p*bestQ<bestP*q) {
                    bestP=p;bestQ=q;std::copy(row,row+n,bestRow.begin());
                }
            }
            if (first && !found->exchange(true)) {
                for (int i=0; i<k; ++i) std::cout << row[i] << ' ';
                std::cout << '\n' << std::flush;
            }
            return;
        }
        int lo = row[k-1]+1, hi = cap[k], np = k*(k+1)/2;
        if (k==1) lo=hi=second;
        if (k==2) lo=hi=third;
        for (int w=lo/64; w<=hi/64; ++w) {
            if (first && found->load(std::memory_order_relaxed)) return;
            Word candidates = ~Word(0);
            if (w == lo/64) candidates &= ~Word(0) << (lo%64);
            if (w == hi/64) candidates &= ~Word(0) >> (63-hi%64);
            // An old triple t rules out x if t=x+u+v for any old pair u,v.
            for (int i=0; i<np && candidates; ++i) {
                int pos=64*w+pairs[i], offset=pos%64;
                Word forbidden=triples[pos/64] >> offset;
                if (offset) forbidden |= triples[pos/64+1] << (64-offset);
                candidates &= ~forbidden;
            }
            while (candidates) {
                int x=64*w+__builtin_ctzll(candidates);
                candidates &= candidates-1;
                bool legal=true;
                for(int i=0; i<k && legal; ++i)
                    if(occupied(2*x+row[i])) legal=false;
                if (!legal) continue;
                // x is the new maximum. Thus 3x exceeds all other sums.
                // x+u+v=2x+a implies x+(a+0)=u+v+0, already excluded.
                row[k]=x;
                for(int i=0;i<k;++i) pairs[np+i]=row[i]+x;
                pairs[np+k]=2*x;
                for(int i=0;i<np+k+1;++i) toggle(x+pairs[i]);
                visit(k+1);
                for(int i=0;i<np+k+1;++i) toggle(x+pairs[i]);
                if(first && found->load(std::memory_order_relaxed)) return;
            }
        }
    }
};

int main(int argc,char** argv) {
    if(argc!=5) return 2;
    int n=std::stoi(argv[1]), p=std::stoi(argv[2]), q=std::stoi(argv[3]);
    std::string mode(argv[4]);
    if((mode!="strict" && mode!="inclusive" && mode!="witness" && mode!="optimal") ||
       n<3 || n>maxDepth || p<=0 || q<=0 || (long long)p*n*n*n/q>maxCap) return 2;
    std::atomic<bool> found(false);
    Search base{};
    base.n=n; base.first=mode=="witness"; base.optimize=mode=="optimal"; base.found=&found;
    for(int i=0;i<n;++i)
        base.cap[i]=((long long)p*(i+1)*(i+1)*(i+1)-(mode=="strict"))/q;
    std::vector<std::pair<int,int>> jobs;
    for(int a=1;a<=base.cap[1];++a)
        for(int b=a+1;b<=base.cap[2];++b) jobs.emplace_back(a,b);
    std::array<Word,maxDepth+1> total{};
    total[0]=total[1]=1; total[2]=base.cap[1];
    #pragma omp parallel for schedule(dynamic)
    for(int j=0;j<(int)jobs.size();++j) {
        Search s{};
        s.n=base.n; s.first=base.first; s.optimize=base.optimize; s.found=base.found;
        std::copy(base.cap,base.cap+n,s.cap);
        s.second=jobs[j].first; s.third=jobs[j].second;
        s.visit(1);
        #pragma omp critical
        {
            for(int i=3;i<=n;++i) total[i]+=s.counts[i];
            if(s.bestQ>0 && (base.bestQ==0 || s.bestP*base.bestQ<base.bestP*s.bestQ)) {
                base.bestP=s.bestP;base.bestQ=s.bestQ;base.bestRow=s.bestRow;
            }
        }
    }
    if (base.optimize && base.bestQ) {
        std::cout<<base.bestP<<'/'<<base.bestQ<<'\n';
        for(int i=0;i<n;++i) std::cout<<base.bestRow[i]<<(i+1==n?'\n':' ');
    }
    if (!base.first) {
        for(int i=0;i<=n;++i) std::cout<<total[i]<<(i==n?'\n':' ');
    } else if (!found) std::cout<<"none\n";
}
