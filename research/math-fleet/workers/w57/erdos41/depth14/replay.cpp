// Independent depth-14 replay. A triple sum t forbids every prospective x
// for which t-x is an existing pair sum. Read the reversed pair indicator
// to eliminate these x a word at a time, then test all remaining candidates
// by attempting to insert every new unordered triple into the old sum table.
#include <array>
#include <cstdint>
#include <iostream>
#include <vector>
#include <omp.h>

using Bits = std::uint64_t;
constexpr int depth = 14;
constexpr int numerator = 1297, denominator = 2197;
constexpr int capacity = (numerator*depth*depth*depth-1)/denominator;
constexpr int pivot = 3*capacity;
using Counts = std::array<Bits, depth+1>;

struct Replay {
    int row[depth]{};
    int sums[depth*(depth+1)*(depth+2)/6]{};
    bool taken[3*capacity+1]{};
    Bits reflected[(pivot+capacity)/64+3]{};
    Counts counts{};

    void toggle_pair(int sum) {
        int index = pivot - sum;
        reflected[index / 64] ^= Bits(1) << (index % 64);
    }

    bool enter(int k, int x, int oldCount) {
        // Include repetends independently of any arithmetic collision criterion.
        row[k] = x;
        int written = oldCount;
        for (int j=0; j<=k; ++j) {
            for (int i=0; i<=j; ++i) {
                int value = x + row[i] + row[j];
                if (taken[value]) {
                    while (written>oldCount) taken[sums[--written]] = false;
                    return false;
                }
                taken[value] = true;
                sums[written++] = value;
            }
        }
        for (int i=0; i<=k; ++i) toggle_pair(x+row[i]);
        return true;
    }

    void visit(int k, int oldCount) {
        ++counts[k];
        if (k==depth) return;
        int j=k+1, last=(numerator*j*j*j-1)/denominator;
        int first=row[k-1]+1;
        int newCount=oldCount+(k+1)*(k+2)/2;
        for (int w=first/64; w<=last/64; ++w) {
            Bits mask=~Bits(0);
            if (w==first/64) mask &= ~Bits(0) << (first%64);
            if (w==last/64) mask &= ~Bits(0) >> (63-last%64);
            // In descending insertion order the largest old triple sums
            // typically hit the high candidate windows first.
            for (int m=oldCount-1; m>=0 && mask; --m) {
                int start=pivot-sums[m]+64*w;
                int shift=start%64;
                Bits forbidden=reflected[start/64] >> shift;
                if (shift) forbidden |= reflected[start/64+1] << (64-shift);
                mask &= ~forbidden;
            }
            while (mask) {
                int x=64*w+__builtin_ctzll(mask);
                mask &= mask-1;
                if (!enter(k,x,oldCount)) continue;
                visit(k+1,newCount);
                for (int i=0; i<=k; ++i) toggle_pair(x+row[i]);
                for (int i=oldCount; i<newCount; ++i) taken[sums[i]]=false;
            }
        }
    }
};

int main() {
    Counts total{};
    total[0]=total[1]=1;
    int cap2=(numerator*8-1)/denominator, cap3=(numerator*27-1)/denominator;
    total[2]=cap2;
    #pragma omp parallel for collapse(2) schedule(dynamic)
    for (int a=1; a<=cap2; ++a) for(int b=1; b<=cap3; ++b) {
        if (b<=a) continue;
        Replay r;
        r.enter(0,0,0);
        r.enter(1,a,1);
        if (!r.enter(2,b,4)) continue;
        r.visit(3,10);
        #pragma omp critical
        for (int i=3; i<=depth; ++i) total[i]+=r.counts[i];
    }
    for (int i=0; i<=depth; ++i) std::cout<<total[i]<<(i==depth?'\n':' ');
}
