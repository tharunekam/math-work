# Complete shifted-Hankel check through order 4,096

The right-infinite word is the fixed point, starting with 1, of 1→12, 2→23, 3→14, 4→32. Each letter has its displayed integer value. For n≥1 and k≥0, put H(n,k)=det(w[k+i+j]) for 0≤i,j<n and H(0,k)=1. The computation certifies H(n,k)≠0 for **all** shifts and all orders 1 through 4,096.

## Coverage

Iterate the substitution on 1. The first prefix whose adjacent-pair set is unchanged by another application and which already contains all four letters supplies exactly the legal bigrams. In fact, the next pair set consists of all internal pairs of the four images and the pair of letters across each substituted adjacent pair. Hence it is closed forever. Every finite factor occurs in such an iterated prefix. The legal pairs 12,14,21,22,23,31,32,41,42 have first indices 0,6,23,1,2,5,3,11,7 in the unexpanded word.

For maximum order N, let s be the least power of 2 with s≥2N−1. The word is a concatenation of s-letter blocks, the d-fold images of consecutive letters with s=2^d. Every matrix of order n≤N reads one factor of length 2n−1. This factor starts at an offset j<s in the first block of one of the nine ordered block pairs and fits in their concatenation. Thus checking s starts for every bigram covers every shift, with repetitions allowed.

## Computation

Desnanot–Jacobi condensation gives H(n,k)H(n−2,k+2)=H(n−1,k)H(n−1,k+2)−H(n−1,k+1)². All arithmetic in search.cpp uses the prime field of order 2^61−1 and 128-bit products. Batch inversion uses prefix products. At each order the software checks all available centers in each two-block word, including the first s required; if any value vanishes modulo the prime it stops rather than dividing by zero. Since all checked values are nonzero, they certify nonzero integer determinants. An actual modular zero would require exact integer verification. No such event occurred. At N=4096, s=8192 and 301,989,888 windows are counted with their representative multiplicities. This is a finite-order result.

The independent exact_small.py computes the fixed word with a most-significant-bit state machine and checks integer determinants by fraction-free Bareiss elimination, allowing row swaps. It checks every representative window at orders 1 through 16 by comparing a modular fingerprint of all entries, in order, against the native computation; 1,685 different factors and 4,608 windows were checked. The 2,048 intermediate receipt was produced by the same mathematical native implementation before adding low-order fingerprints; the 4,096 receipt and differential are from the final native source.

From this directory run:

```sh
g++ -std=c++17 -O3 -Wall -Wextra -Werror -o search-bin search.cpp
./search-bin 16 > small16.json
python3 exact_small.py
./search-bin 4096
```
