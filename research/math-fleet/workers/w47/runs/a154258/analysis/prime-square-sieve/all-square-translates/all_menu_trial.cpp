#include <gmpxx.h>
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <fstream>
#include <iostream>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>

using Integer = std::uint64_t;
constexpr unsigned range_end = (1u << 21) + 1;

void write_raw(const std::string& path, const mpz_class& value) {
    FILE* stream = std::fopen(path.c_str(), "wb");
    if (!stream) throw std::runtime_error("could not open " + path);
    const auto bytes = mpz_out_raw(stream, value.get_mpz_t());
    if (!bytes || std::fclose(stream)) throw std::runtime_error("could not write " + path);
}

int main(int argc, char** argv) {
    if (argc != 3) return 2;
    std::ifstream menus(argv[1]);
    if (!menus) return 2;
    std::array<mpz_class, 32> partial;
    for (auto& n : partial) n = 1;
    std::size_t count = 0, roots = 0;
    Integer minimum = UINT64_MAX, maximum = 0;
    for (std::string line; std::getline(menus, line); ) {
        std::istringstream row(line);
        Integer m;
        if (!(row >> m)) return 3;
        ++roots;
        for (Integer d; row >> d; ) {
            if (d >= m*m) return 4;
            const Integer p = m*m-d;
            if (p <= range_end || p >= Integer(range_end)*range_end) return 4;
            minimum = std::min(p,minimum); maximum = std::max(p,maximum);
            mpz_class v(p);
            std::size_t k = 0;
            for (std::size_t c=count; c&1; c >>= 1,++k) {
                v *= partial.at(k);
                partial[k] = 1;
            }
            partial.at(k)=std::move(v);
            ++count;
        }
        if (!row.eof()) return 4;
    }
    mpz_class product = 1, factorial, inverse;
    for (const auto& v : partial) product *= v;
    if (count != 1010891 || roots != 18587) return 5;
    std::cerr << "built " << count << " prime candidates, "
              << mpz_sizeinbase(product.get_mpz_t(),2) << " product bits" << std::endl;
    mpz_fac_ui(factorial.get_mpz_t(),range_end);
    std::cerr << "built interval product: " << mpz_sizeinbase(factorial.get_mpz_t(),2) << " bits" << std::endl;
    if (!mpz_invert(inverse.get_mpz_t(),factorial.get_mpz_t(),product.get_mpz_t())) return 6;
    if ((factorial*inverse)%product != 1) return 7;
    const std::string path=argv[2];
    write_raw(path+"/factorial.mpz",factorial);
    write_raw(path+"/menu-product.mpz",product);
    write_raw(path+"/factorial-inverse.mpz",inverse);
    std::cout << "roots " << roots << " factors " << count << " minimum " << minimum
              << " maximum " << maximum << " factorial_top " << range_end
              << " product_bits " << mpz_sizeinbase(product.get_mpz_t(),2)
              << " factorial_bits " << mpz_sizeinbase(factorial.get_mpz_t(),2)
              << " inverse_bits " << mpz_sizeinbase(inverse.get_mpz_t(),2)
              << " checked_residue 1" << std::endl;
}
