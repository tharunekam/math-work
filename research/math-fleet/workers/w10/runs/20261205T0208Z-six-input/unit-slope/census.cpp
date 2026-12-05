#include <algorithm>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

using U = std::uint64_t;

static U isqrt(U n) {
    U r = static_cast<U>(std::sqrt(static_cast<long double>(n)));
    while ((r + 1) * (r + 1) <= n) ++r;
    while (r * r > n) --r;
    return r;
}

// q(n) is the largest integer whose square divides n.
static std::vector<unsigned short> squareparts(int top) {
    std::vector<unsigned short> q(top + 1, 1);
    int limit = static_cast<int>(isqrt(top));
    std::vector<bool> composite(limit + 1);
    for (int p = 2; p <= limit; ++p) {
        if (composite[p]) continue;
        for (int j = p + p; j <= limit; j += p) composite[j] = true;
        U power = U(p) * p;
        while (power <= static_cast<U>(top)) {
            for (U j = power; j <= static_cast<U>(top); j += power) q[j] *= p;
            if (power > U(top) / (U(p) * p)) break;
            power *= U(p) * p;
        }
    }
    return q;
}

int main(int argc, char **argv) {
    if (argc != 5 && argc != 6) throw std::runtime_error("B X C small-mark-threshold [first-slope]");
    int a = argc == 6 ? std::stoi(argv[5]) : 1;
    int B = std::stoi(argv[1]), X = std::stoi(argv[2]), threshold = std::stoi(argv[4]);
    U C = std::stoull(argv[3]);
    if (a < 1 || a >= B || B > 4096 || X < 1 || X > 32768 || C <= U(B) || C > 100000000000ULL || threshold < 2)
        throw std::runtime_error("outside supported range");
    auto q = squareparts(B * X + 1);
    std::vector<std::vector<int>> unity(X + 1);
    for (int x = 1; x <= X; ++x)
        for (int r = 0; r < x; ++r)
            if ((U(r) * r) % x == U(1 % x)) unity[x].push_back(r);
    for (int b = a + 1; b <= B; ++b) {
        std::vector<std::pair<U,int>> hits;
        U regular_hits = 0;
        for (int x = 1; x <= X; ++x) {
            U A = U(a) * x + 1, D = U(b) * x + 1;
            U i = A / (U(q[A]) * q[A]), j = D / (U(q[D]) * q[D]);
            U g = std::gcd(i,j), k = (i/g)*(j/g), v = U(q[A])*q[D]*g;
            U last = isqrt((C*x+1)/k), first = isqrt((U(b)*x+1)/k)+1;
            if (last < first) continue;
            for (int r : unity[x]) {
                U residue = (v * r) % x;
                U start = first + (residue + x - (first % x)) % x;
                for (U z = start; z <= last; z += x) {
                    U c = (k*z*z-1)/x;
                    if (c == U(a+b)+U(a)*b*x) ++regular_hits;
                    else hits.emplace_back(c, x);
                }
            }
        }
        std::sort(hits.begin(),hits.end());
        U rich = 0;
        for (std::size_t i=0; i<hits.size();) {
            auto c=hits[i].first; std::size_t end=i+1;
            while (end<hits.size() && hits[end].first==c) ++end;
            U step = U(a)*b;
            bool regular = c>U(a+b) && (c-a-b)%step==0 && (c-a-b)/step<=U(X);
            if (int(end-i)+int(regular)>=threshold) {
                std::vector<int> marks;
                for (auto jj=i; jj<end; ++jj) marks.push_back(hits[jj].second);
                if (regular) marks.push_back(static_cast<int>((c-a-b)/step));
                std::sort(marks.begin(),marks.end());
                std::cout<<"M "<<b<<" "<<c;
                for (int x: marks) std::cout<<" "<<x;
                std::cout<<"\n"; ++rich;
            }
            i=end;
        }
        std::cout<<"B "<<b<<" "<<hits.size()<<" "<<regular_hits<<" "<<rich<<"\n";
        if (b%64==0) std::cout.flush();
    }
}
