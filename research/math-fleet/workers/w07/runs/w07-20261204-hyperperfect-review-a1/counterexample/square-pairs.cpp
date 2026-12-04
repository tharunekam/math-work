#include <algorithm>
#include <cstdint>
#include <iostream>
#include <vector>

using Integer = std::uint64_t;

// k*σ(mq)=(k+1)mq+k-1, m=p²r², and q a distinct prime.
// For p,r<=4096, every intermediate below is smaller than 2^63.
int main() {
    constexpr Integer limit = 4096;
    std::vector<Integer> primes;
    for (Integer n=3; n<=limit; n+=2) {
        bool prime = true;
        for (Integer d=3; d<=n/d; d+=2)
            if (n%d==0) { prime=false; break; }
        if (prime) primes.push_back(n);
    }
    Integer pairs=0, tested=0, divisible=0, shape=0;
    for (Integer p: primes) for (Integer r: primes) {
        if (r<=p) continue;
        ++pairs;
        const Integer m=p*p*r*r, sigma=(p*p+p+1)*(r*r+r+1), b=sigma-m;
        const Integer highest=std::min(p-2,(m-1)/b);
        for (Integer k=3; k<=highest; k+=2) {
            ++tested;
            const Integer den=m-k*b, num=k*(sigma-1)+1;
            if (num%den) continue;
            ++divisible;
            const Integer q=num/den;
            if (q<=k || q%4!=1 || q==p || q==r) continue;
            ++shape;
            std::cout << "candidate " << k << " " << p << " " << r << " " << q << "\n";
        }
    }
    std::cout << "summary " << pairs << " " << tested << " " << divisible << " " << shape << "\n";
}
