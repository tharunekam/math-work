// Batch gcd(53^786432+1, (2c)^1572864-1) for c = 1 mod 4.
#include <gmpxx.h>
#include <array>
#include <charconv>
#include <iostream>
#include <stdexcept>
#include <string_view>
#include <utility>
#include <vector>

using Hit = std::pair<unsigned, mpz_class>;

mpz_class common_divisor(const mpz_class& a, const mpz_class& b) {
    mpz_class g;
    mpz_gcd(g.get_mpz_t(), a.get_mpz_t(), b.get_mpz_t());
    return g;
}

mpz_class term(unsigned c, unsigned exponent, const mpz_class& modulus) {
    mpz_class base=mpz_class(c)*2, residue;
    mpz_powm_ui(residue.get_mpz_t(),base.get_mpz_t(),exponent,modulus.get_mpz_t());
    return residue-1;
}

std::vector<Hit> scan(unsigned first, unsigned last, unsigned exponent,
                      const mpz_class& modulus, bool report) {
    constexpr unsigned batch_size=8;
    mpz_class product=1;
    std::vector<Hit> hits;
    unsigned begin=first, count=0;
    for (unsigned c=first;;c+=4) {
        product=product*term(c,exponent,modulus)%modulus;
        ++count;
        if (count==batch_size || c==last) {
            const mpz_class group=common_divisor(product,modulus);
            if (report) {
                std::cout << "first=" << begin << " last=" << c << " count=" << count
                          << " product_mod_1000000007=" << mpz_fdiv_ui(product.get_mpz_t(),1000000007)
                          << " batch_gcd=" << (group==1 ? "1" : "nontrivial") << std::endl;
            }
            if (group!=1) {
                const auto before=hits.size();
                for (unsigned k=begin;;k+=4) {
                    const mpz_class g=common_divisor(term(k,exponent,modulus),modulus);
                    if (g>1) {
                        hits.emplace_back(k,g);
                        if (report) std::cout << "hit c=" << k << " gcd_hex=" << g.get_str(16) << std::endl;
                    }
                    if (k==c) break;
                }
                if (hits.size()==before) throw std::runtime_error("batch failed to isolate");
            }
            product=1;
            count=0;
            if (c!=last) begin=c+4;
        }
        if (c==last) break;
    }
    return hits;
}

void self_test() {
    const std::vector<Hit> expected{{5,11},{9,221},{17,143},{25,17},{33,13}};
    if (scan(1,33,4,2431,false)!=expected)
        throw std::runtime_error("saturated batch or short final batch failed");
    if (!scan(1,5,4,221,false).empty())
        throw std::runtime_error("negative control failed");
    for (unsigned c=1;c<=33;c+=4) {
        const mpz_class x=2*c;
        const mpz_class exact=x*x*x*x-1;
        if (common_divisor(exact,2431)!=common_divisor(term(c,4,2431),2431))
            throw std::runtime_error("direct polynomial check failed");
    }
    std::cout << "controls=passed contaminated_batch_all_factors_isolated=5 negative_cases=2\n";
}

unsigned parse(std::string_view s) {
    unsigned v=0;
    auto [end,error]=std::from_chars(s.data(),s.data()+s.size(),v);
    if (error!=std::errc{} || end!=s.data()+s.size() || v%4!=1)
        throw std::invalid_argument("bounds must be positive integers congruent to 1 modulo 4");
    return v;
}

int main(int argc, char** argv) {
    if (argc==2 && std::string_view(argv[1])=="--self-test") { self_test(); return 0; }
    if (argc!=3) { std::cerr << "usage: cofactor-residual FIRST LAST | --self-test\n"; return 2; }
    const unsigned first=parse(argv[1]), last=parse(argv[2]);
    if (last<first) throw std::invalid_argument("descending bounds");
    constexpr unsigned exponent=1572864;
    mpz_class sum;
    mpz_ui_pow_ui(sum.get_mpz_t(),53,786432);
    sum+=1;
    std::cout << "GMP=" << gmp_version << " sum_bits=" << mpz_sizeinbase(sum.get_mpz_t(),2)
              << " exponent=" << exponent << " first=" << first << " last=" << last << std::endl;
    const auto hits=scan(first,last,exponent,sum,true);
    // Independently construct the full unreduced powers at both endpoints.
    for (unsigned c : std::array<unsigned,2>{first,last}) {
        mpz_class x=mpz_class(c)*2, full;
        mpz_pow_ui(full.get_mpz_t(),x.get_mpz_t(),exponent);
        const mpz_class check=common_divisor(full-1,sum);
        if (check!=common_divisor(term(c,exponent,sum),sum))
            throw std::runtime_error("independent endpoint gcd mismatch");
        std::cout << "direct_endpoint=" << c << " gcd_hex=" << check.get_str(16) << std::endl;
    }
    if (!hits.empty()) {
        mpz_class a;
        mpz_ui_pow_ui(a.get_mpz_t(),53,262144);
        const mpz_class pure=(a+1)/2, triple=a*(a-1)+1;
        if (2*pure*triple!=sum) throw std::runtime_error("factorization identity failed");
        for (const auto& [c,g] : hits) {
            const auto gp=common_divisor(g,pure), gt=common_divisor(g,triple);
            std::cout << "diagnostic c=" << c << " pure_intersection_hex=" << gp.get_str(16)
                      << " triple_intersection_hex=" << gt.get_str(16) << std::endl;
        }
    }
    std::cout << "checked=" << (last-first)/4+1 << " nontrivial=" << hits.size() << std::endl;
}
