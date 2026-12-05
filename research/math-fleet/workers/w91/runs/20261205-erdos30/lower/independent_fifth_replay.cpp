// Independently replay the eight integers in each trace-phase certificate.
// Compile with c++ -std=c++17 -O3 -Wall -Wextra -Werror.
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

using Word = std::uint32_t;
using Wide = std::uint64_t;
constexpr Word limit = 65536;

void require(bool condition, const char* message) {
    if (!condition) throw std::runtime_error(message);
}

std::vector<Word> primes_through_limit() {
    std::vector<bool> composite(limit + 1);
    std::vector<Word> primes;
    for (Word p = 2; p <= limit; ++p) {
        if (composite[p]) continue;
        primes.push_back(p);
        for (Wide m = Wide(p) * p; m <= limit; m += p) composite[m] = true;
    }
    return primes;
}

struct Field {
    Word q, p, degree, reduction;
    std::vector<Word> logarithm, exponential;

    Word add(Word a, Word b) const {
        if (degree == 1) return a + b < p ? a + b : a + b - p;
        if (p == 2) return a ^ b;
        Word result = 0, place = 1;
        while (a || b) {
            result += ((a % p + b % p) % p) * place;
            a /= p;
            b /= p;
            place *= p;
        }
        return result;
    }

    Word digit_scale(Word a, Word scalar) const {
        Word result = 0, place = 1;
        while (a) {
            result += (a % p * scalar % p) * place;
            a /= p;
            place *= p;
        }
        return result;
    }

    Field(Word order, Word prime, Word d, Word h)
        : q(order), p(prime), degree(d), reduction(h) {
        if (degree == 1) {
            require(h == 0, "nonzero base prime modulus encoding");
            return;
        }
        require(h > 0 && h < q, "invalid extension modulus");
        logarithm.assign(q, q);
        exponential.resize(2 * (q - 1));
        Word x = 1, top = q / p;
        for (Word i = 0; i < q - 1; ++i) {
            require(x && logarithm[x] == q, "polynomial quotient does not have a primitive residue class");
            logarithm[x] = i;
            exponential[i] = exponential[i + q - 1] = x;
            x = add((x % top) * p, digit_scale(reduction, x / top));
        }
        require(x == 1, "primitive residue failed to return to one");
    }

    Word multiply(Word a, Word b) const {
        if (degree == 1) return Wide(a) * b % p;
        return a && b ? exponential[logarithm[a] + logarithm[b]] : 0;
    }

    Word negative(Word a) const {
        return p == 2 ? a : digit_scale(a, p - 1);
    }
};

using Matrix = std::array<Word, 4>;
constexpr Matrix identity{1, 0, 0, 1};

Matrix product(const Field& f, const Matrix& a, const Matrix& b) {
    Matrix out{};
    for (unsigned i = 0; i < 2; ++i)
        for (unsigned j = 0; j < 2; ++j)
            out[2*i+j] = f.add(f.multiply(a[2*i],b[j]),f.multiply(a[2*i+1],b[2+j]));
    return out;
}

Matrix power(const Field& f, Matrix a, Wide n) {
    Matrix r = identity;
    while (n) {
        if (n & 1) r = product(f,r,a);
        n /= 2;
        if (n) a = product(f,a,a);
    }
    return r;
}

void check_order(const Field& f, Word t, Word neg_n, const std::vector<Word>& primes) {
    const Matrix x{0,neg_n,1,t};  // Multiplication by X in the basis (1,X).
    const Wide order = Wide(f.q) * f.q - 1;
    const auto check_factor = [&](Wide ell) {
        require(power(f,x,order/ell) != identity, "short quadratic multiplicative order");
    };
    require(power(f,x,order) == identity, "quadratic multiplicative order does not divide q^2-1");
    Wide rest = order;
    for (Word p : primes) {
        if (Wide(p) * p > rest) break;
        if (rest % p) continue;
        check_factor(p);
        do { rest /= p; } while (rest % p == 0);
    }
    if (rest > 1) check_factor(rest);
}

void check_arc(const Field& f, Word t, Word neg_n, Word a, Word b) {
    require(a || b, "zero trace phase");
    for (Word i = 0; i < 2*f.q+3; ++i) {
        require(a != 1, "a marked site occurs in the claimed arc");
        Word next;
        if (f.degree == 1) next = (Wide(t)*b + Wide(neg_n)*a) % f.p;
        else next = f.add(f.multiply(t,b),f.multiply(neg_n,a));
        a = b;
        b = next;
    }
}

int main(int argc, char** argv) {
    try {
        require(argc == 2, "pass the exact certificate file");
        std::ifstream in(argv[1]);
        require(in.good(), "could not open the certificate");
        const auto primes = primes_through_limit();
        std::map<Word,std::pair<Word,Word>> expected;
        for (Word p : primes)
            for (Wide q = p, d = 1; q <= limit; q *= p, ++d)
                if (q >= 7) expected.emplace(q,std::make_pair(p,d));
        Wide sites = 0;
        Word extensions = 0;
        for (const auto& entry : expected) {
            Word q,p,k,h,t,n,u,v;
            require(bool(in >> q >> p >> k >> h >> t >> n >> u >> v), "incomplete input row");
            require(q == entry.first && std::make_pair(p,k) == entry.second, "wrong prime power or row ordering");
            require(t<q && n<q && u<q && v<q, "coefficient out of range");
            const Field f(q,p,k,h);
            Word neg_n = f.negative(n);
            check_order(f,t,neg_n,primes);
            check_arc(f,t,neg_n,u,v);
            sites += 2*q+3;
            extensions += k > 1;
        }
        std::string extra;
        require(!(in >> extra) && in.eof(), "unexpected trailing data");
        std::cout << "{\"prime_powers\":" << expected.size() << ",\"primes\":" << expected.size()-extensions
                  << ",\"proper_powers\":" << extensions << ",\"empty_sites_replayed\":" << sites << "}\n";
        return 0;
    } catch (const std::exception& e) {
        std::cerr << e.what() << '\n';
        return 1;
    }
}
