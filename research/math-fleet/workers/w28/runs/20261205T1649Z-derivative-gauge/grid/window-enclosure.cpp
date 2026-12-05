// Enclose finite Euler-window masses using integer grid propagation.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>
using U64 = std::uint64_t;

bool prime(unsigned p) {
    if (p < 2) return false;
    for (unsigned q = 2; q <= p/q; ++q)
        if (p % q == 0) return false;
    return true;
}

int main(int argc, char** argv) {
    if (argc != 4) throw std::runtime_error("arguments: grid_bits first_k last_k");
    const int bits = std::stoi(argv[1]), first = std::stoi(argv[2]), last = std::stoi(argv[3]);
    if (bits < 9 || bits > 28 || first < 6 || last < first || last > bits)
        throw std::runtime_error("invalid grid or scale range");
    const unsigned N = 1u << bits, lower = (std::uint64_t(3)*N)/5;
    constexpr U64 mass = U64(1) << 62;
    constexpr unsigned marks = 16, guard = (marks+1)/2 + 1;
    if (5*N/8 - (N >> first) < lower + guard)
        throw std::runtime_error("the lower grid sink intersects a requested bound");
    std::vector<U64> weights(N-lower+1, 0);
    weights.back() = mass;
    unsigned next = 2, prime_count = 0;
    auto interval_mass = [&](unsigned lo, unsigned hi) {
        U64 sum = 0;
        for (unsigned i = lo; i < hi; ++i) sum += weights[i-lower];
        return sum;
    };

    for (int k = first; k <= last; ++k) {
        unsigned cutoff;
        if (!(std::cin >> cutoff) || cutoff < next-1)
            throw std::runtime_error("missing or decreasing prime cutoff");
        while (next <= cutoff) {
            const unsigned p = next++;
            if (!prime(p)) continue;
            ++prime_count;
            // Increasing index means incoming mass at a smaller index is processed next prime.
            for (unsigned index = lower; index <= N; ++index) {
                U64& at = weights[index-lower];
                if (at < p) continue;
                const unsigned destination = index - (index + p/2)/p;
                if (destination == index) continue;
                const U64 take = at / p;
                at -= take;
                if (destination >= lower) weights[destination-lower] += take;
            }
        }
        U64 width = N >> k;
        auto write_window = [&](unsigned lo, unsigned hi) {
            const U64 inner = (hi-lo > 2*guard) ? interval_mass(lo+guard,hi-guard) : 0;
            const U64 outer = interval_mass(lo-guard,hi+guard);
            std::cout << "[" << inner << "," << outer << "]";
        };
        std::cout << "{\"k\":" << k << ",\"N\":" << N << ",\"P\":" << next-1
                  << ",\"prime_count\":" << prime_count << ",\"M\":" << mass
                  << ",\"K\":" << marks << ",\"guard\":" << guard
                  << ",\"grid_masses\":{";
        bool seen = false;
        for (unsigned centre : {3*N/4, 5*N/8}) {
            if (seen) std::cout << ",";
            seen = true;
            std::cout << (centre == 3*N/4 ? "\"3/4\":[" : "\"5/8\":[");
            write_window(centre-width,centre);
            std::cout << ",";
            write_window(centre,centre+width);
            std::cout << "]";
        }
        std::cout << "}}" << std::endl;
    }
}
