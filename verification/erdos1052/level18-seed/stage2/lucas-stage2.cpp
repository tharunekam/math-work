// Williams p+1 stage II for trace 51, B1 = 4096. The input is the canonical
// hexadecimal trace exported by lucas-plus --export-stage1. With stride w,
// a prime ell = kw +/- j is tested by the difference V_kw(x) - V_j(x).
#include <gmpxx.h>
#include <algorithm>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

using Index = std::pair<unsigned, unsigned>;

struct BatchResult {
    unsigned primes = 0;
    unsigned differences = 0;
    unsigned batches = 0;
    std::set<mpz_class> divisors;
};

mpz_class trace_step(const mpz_class& x, const mpz_class& current,
                     const mpz_class& previous, const mpz_class& n) {
    mpz_class next = x * current - previous;
    mpz_mod(next.get_mpz_t(), next.get_mpz_t(), n.get_mpz_t());
    return next;
}

std::vector<mpz_class> traces(const mpz_class& x, unsigned bound, const mpz_class& n) {
    std::vector<mpz_class> values(bound + 1);
    values[0] = 2 % n;
    if (bound == 0) return values;
    values[1] = x % n;
    for (unsigned k = 2; k <= bound; ++k)
        values[k] = trace_step(x, values[k-1], values[k-2], n);
    return values;
}

mpz_class gcd_of(const mpz_class& x, const mpz_class& n) {
    mpz_class result;
    mpz_gcd(result.get_mpz_t(), x.get_mpz_t(), n.get_mpz_t());
    return result;
}

std::map<Index, std::vector<unsigned>> groups(unsigned b1, unsigned b2, unsigned stride) {
    std::vector<bool> composite(b2 + 1);
    for (unsigned p = 2; p <= b2 / p; ++p)
        if (!composite[p])
            for (unsigned k = p*p; k <= b2; k += p) composite[k] = true;
    std::map<Index, std::vector<unsigned>> result;
    for (unsigned ell = std::max(2u, b1+1); ell <= b2; ++ell) {
        if (composite[ell]) continue;
        unsigned k = (ell + stride/2) / stride;
        unsigned j = k*stride > ell ? k*stride - ell : ell - k*stride;
        result[{k,j}].push_back(ell);
    }
    return result;
}

BatchResult stage_two(const mpz_class& n, const mpz_class& x, unsigned b1, unsigned b2,
                      unsigned stride, unsigned batch_size, bool verbose) {
    if (n <= 2 || x < 0 || x >= n || b2 <= b1 || stride < 2 || batch_size == 0)
        throw std::invalid_argument("invalid stage parameters");
    auto grouped = groups(b1,b2,stride);
    auto small = traces(x, stride, n);
    auto large = traces(small[stride], (b2 + stride/2)/stride, n);
    BatchResult result;
    mpz_class product = 1;
    std::vector<Index> pending;
    auto flush = [&]() {
        const auto divisor = gcd_of(product,n);
        ++result.batches;
        if (verbose)
            std::cout << "batch=" << result.batches << " differences=" << pending.size()
                      << " gcd=" << (divisor == n ? "whole_modulus" : divisor.get_str(16)) << '\n';
        if (divisor != 1) {
            for (const auto& index : pending) {
                const auto& [k,j] = index;
                auto split = gcd_of(large[k]-small[j],n);
                if (split != 1) {
                    result.divisors.insert(split);
                    if (verbose) {
                        std::cout << "intersection k=" << k << " j=" << j << " primes=";
                        for (auto ell : grouped.at(index)) std::cout << ell << ' ';
                        std::cout << "divisor_hex=" << (split == n ? "whole_modulus" : split.get_str(16)) << '\n';
                    }
                }
            }
        }
        pending.clear();
        product = 1;
    };
    for (const auto& [index, primes] : grouped) {
        const auto& [k,j] = index;
        product *= large[k]-small[j];
        mpz_mod(product.get_mpz_t(), product.get_mpz_t(), n.get_mpz_t());
        ++result.differences;
        result.primes += primes.size();
        pending.push_back(index);
        if (pending.size() == batch_size) flush();
    }
    if (!pending.empty()) flush();
    return result;
}

void check_controls() {
    // The complete direct trace sequence is small in these controls. Each direct
    // hit at either kw-j or kw+j must be detected by the grouped difference.
    for (unsigned n : {143u,667u,1363u}) {
        for (unsigned x : {3u,14u,51u}) {
            auto grouped = groups(5,31,10);
            auto direct = traces(x,45,n);
            auto large = traces(direct[10],3,n);
            for (const auto& [index,primes] : grouped) {
                const auto [k,j] = index;
                const mpz_class diff = large[k]-direct[j];
                const unsigned center = 10*k;
                const mpz_class identity = diff*diff - (direct[center+j]-2)*(direct[center-j]-2);
                if (identity % n != 0) throw std::runtime_error("trace product identity failed");
                auto a = gcd_of(diff,n);
                for (auto ell : primes) {
                    if (gcd_of(direct[ell]-2,n) != 1 && a == 1)
                        throw std::runtime_error("a direct hit was missed");
                }
            }
        }
    }
    const mpz_class modulus=29*47;
    const mpz_class x=traces(51,60,modulus).back();
    const auto result=stage_two(modulus,x,5,31,10,64,false);
    if (gcd_of(x-2,modulus)!=1 || !result.divisors.count(29) || !result.divisors.count(47))
        throw std::runtime_error("failed to recover both control factors from one saturated batch");
    auto whole = stage_two(101,2,5,31,10,3,false);
    if (!whole.divisors.count(101)) throw std::runtime_error("whole-modulus control failed");
    std::cout << "controls=passed positive_factors=29,47 direct_trace_checks=passed whole_modulus=recognized\n";
}

int main(int argc, char** argv) {
    if (argc != 2) return 2;
    if (std::string(argv[1]) == "--self-test") { check_controls(); return 0; }
    std::ifstream file(argv[1]);
    std::string token, extra;
    mpz_class x;
    if (!(file >> token) || (file >> extra) || x.set_str(token,16) != 0)
        throw std::runtime_error("expected one hexadecimal stage-I trace");
    mpz_class n;
    mpz_ui_pow_ui(n.get_mpz_t(),53,262144);
    n = (n+1)/2;
    if (x < 0 || x >= n || gcd_of(x-2,n) != 1)
        throw std::runtime_error("stage-I trace is outside the modulus or already gives a nonunit gcd");
    std::cout << "trace_mod_1000000007=" << mpz_fdiv_ui(x.get_mpz_t(),1000000007)
              << " B1=4096 B2=16384 stride=210 batch=64\n";
    const auto result=stage_two(n,x,4096,16384,210,64,true);
    if (result.primes!=1336) throw std::runtime_error("incomplete prime interval");
    std::cout << "primes=" << result.primes << " differences=" << result.differences
              << " batches=" << result.batches << " nonunit_intersections=" << result.divisors.size() << '\n';
}
