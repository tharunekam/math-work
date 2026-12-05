#include <gmpxx.h>
#include <sys/resource.h>
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <string>
#include <vector>

using Nat = std::uint64_t;
using Clock = std::chrono::steady_clock;

long peak_kib() {
    rusage r{};
    if (getrusage(RUSAGE_SELF, &r) != 0) throw std::runtime_error("getrusage failed");
    return r.ru_maxrss;
}

struct Result {
    bool passed;
    Nat first_duplicate;
    unsigned count;
};

mpz_class pack(const std::vector<Nat>& marks, Nat block, Nat width, unsigned bits, bool reverse) {
    mpz_class result;
    // Reserving once avoids repeatedly growing the buffer for the sparse input.
    mpz_realloc2(result.get_mpz_t(), width * bits);
    for (Nat a : marks) {
        if (a / width != block) continue;
        Nat t = a % width;
        if (reverse) t = width - 1 - t;
        mpz_setbit(result.get_mpz_t(), bits * t);
    }
    return result;
}

Result convolution(const std::vector<Nat>& marks, Nat width, unsigned bits, bool details) {
    if (bits == 0 || bits >= 32 || width == 0 ||
        width > std::numeric_limits<mp_bitcnt_t>::max() / (3 * bits) ||
        marks.size() >= (Nat(1) << bits))
        throw std::invalid_argument("invalid dimensions or radix");
    if (!std::is_sorted(marks.begin(), marks.end()) ||
        std::adjacent_find(marks.begin(), marks.end()) != marks.end() ||
        (!marks.empty() && marks.back() >= 3 * width))
        throw std::invalid_argument("input must be strictly increasing in the three blocks");

    const Nat block_bits = width * bits;
    std::array<mpz_class, 3> counts;
    for (unsigned r = 0; r < 3; ++r) {
        mpz_class upper = pack(marks, r, width, bits, false);
        for (unsigned s = 0; s <= r; ++s) {
            const auto start = Clock::now();
            mpz_class lower = pack(marks, s, width, bits, true);
            mpz_class product;
            mpz_mul(product.get_mpz_t(), upper.get_mpz_t(), lower.get_mpz_t());
            // Release the reversed operand before allocating an extracted half.
            mpz_class().swap(lower);
            mpz_class part;
            if (r > s) {
                mpz_fdiv_r_2exp(part.get_mpz_t(), product.get_mpz_t(), block_bits);
                counts[r-s-1] += part;
            }
            mpz_fdiv_q_2exp(part.get_mpz_t(), product.get_mpz_t(), block_bits);
            counts[r-s] += part;
            if (details) {
                auto seconds = std::chrono::duration<double>(Clock::now()-start).count();
                std::cout << "product " << r << " " << s << " seconds " << seconds
                          << " maxrss_kib " << peak_kib() << std::endl;
            }
        }
    }

    mpz_class ones;
    mpz_setbit(ones.get_mpz_t(), block_bits);
    ones -= 1;
    mpz_divexact_ui(ones.get_mpz_t(), ones.get_mpz_t(), (1UL << bits)-1);
    for (unsigned j = 0; j < 3; ++j) {
        if (mpz_sizeinbase(counts[j].get_mpz_t(), 2) > block_bits)
            throw std::logic_error("unexpected carry beyond the last digit");
        mpz_class low_bits = counts[j] & ones;
        if (low_bits != counts[j]) {
            mpz_class bad = counts[j] ^ low_bits;
            Nat first = mpz_scan1(bad.get_mpz_t(), 0) / bits;
            unsigned multiplicity = 0;
            for (unsigned k = 0; k < bits; ++k)
                multiplicity += unsigned(mpz_tstbit(counts[j].get_mpz_t(), first*bits+k)) << k;
            return {false, j*width+first+1, multiplicity};
        }
    }
    return {true, 0, 0};
}

void exhaustive() {
    int accepted = 0;
    for (unsigned subset=0; subset<(1u<<12); ++subset) {
        std::vector<Nat> marks;
        for (unsigned x=0; x<12; ++x) if (subset & (1u << x)) marks.push_back(x);
        std::array<unsigned, 12> direct{};
        for (Nat a: marks) for (Nat b: marks) if (b>a) ++direct[b-a];
        auto result = convolution(marks,4,4,false);
        bool sidon = std::all_of(direct.begin(),direct.end(),[](unsigned c){return c<=1;});
        if (result.passed != sidon) throw std::logic_error("wrong classification");
        if (!sidon && (direct.at(result.first_duplicate) != result.count || result.count < 2))
            throw std::logic_error("wrong collision witness");
        accepted += result.passed;
    }
    std::cout << "exhaustive subsets 4096 accepted " << accepted << std::endl;
}

int main(int argc,char** argv) {
    try {
        if (argc==2 && std::string(argv[1])=="--exhaustive") {
            exhaustive();
            return 0;
        }
        if (argc!=3) throw std::invalid_argument("expected block width and radix bit count");
        Nat width=std::stoull(argv[1]);
        unsigned bits=std::stoul(argv[2]);
        std::vector<Nat> marks;
        Nat x;
        while (std::cin>>x) marks.push_back(x);
        if (!std::cin.eof()) throw std::invalid_argument("non-integer input");
        auto start=Clock::now();
        auto result=convolution(marks,width,bits,true);
        std::cout << "marks " << marks.size() << " passed " << result.passed
                  << " first_duplicate " << result.first_duplicate << " multiplicity " << result.count
                  << " seconds " << std::chrono::duration<double>(Clock::now()-start).count()
                  << " maxrss_kib " << peak_kib() << std::endl;
        return result.passed ? 0 : 1;
    } catch (const std::exception& error) {
        std::cerr << error.what() << std::endl;
        return 2;
    }
}
