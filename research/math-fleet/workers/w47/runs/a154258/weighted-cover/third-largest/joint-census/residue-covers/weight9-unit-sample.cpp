#include <algorithm>
#include <cstdint>
#include <fstream>
#include <gmpxx.h>
#include <iostream>
#include <random>
#include <set>
#include <utility>
#include <vector>

// Each accepted difference is coprime to every unclassified prime in any sector.
bool separated(const mpz_class& candidate, const std::vector<mpz_class>& values,
               const mpz_class& cofactor) {
    constexpr size_t block = 96;
    std::vector<mpz_class> differences;
    mpz_class divisor;
    for (size_t i = 0; i < values.size(); i += block) {
        differences.clear();
        for (size_t j = i; j < std::min(i + block, values.size()); ++j)
            differences.push_back(candidate - values[j]);
        while (differences.size() > 1) {
            size_t k = 0;
            for (size_t j = 0; j + 1 < differences.size(); j += 2)
                differences[k++] = differences[j] * differences[j+1];
            if (differences.size() % 2) differences[k++] = differences.back();
            differences.resize(k);
        }
        mpz_gcd(divisor.get_mpz_t(), differences[0].get_mpz_t(), cofactor.get_mpz_t());
        if (divisor != 1) return false;
    }
    return true;
}

int main(int argc, char** argv) {
    if (argc != 6) return 2;
    std::ifstream input(argv[1]);
    mpz_class cofactor;
    if (!(input >> cofactor) || cofactor <= 1) return 2;
    const int parity = std::stoi(argv[2]), count = std::stoi(argv[3]), max_index = std::stoi(argv[4]);
    if ((parity != 0 && parity != 1) || count < 1 || max_index < 2) return 2;
    std::vector<mpz_class> f(max_index + 1), v;
    f[1] = 1;
    for (int i = 2; i <= max_index; ++i) f[i] = f[i-1]+f[i-2];
    std::mt19937 generator(717164 + parity);
    std::set<mpz_class> seen;
    std::vector<std::pair<int,int>> accepted;
    auto save = [&]() {
        std::ofstream out(std::string(argv[5])+".part");
        out << "{\"N\":" << accepted.size() << ",\"max_index\":" << max_index
            << ",\"examined\":" << seen.size() << ",\"collision_rejections\":" << seen.size()-v.size()
            << ",\"points\":[";
        for (size_t i = 0; i < accepted.size(); ++i) {
            if (i) out << ',';
            out << '[' << accepted[i].first << ',' << accepted[i].second << ']';
        }
        out << "]}\n";
        out.close();
        if (!out || std::rename((std::string(argv[5])+".part").c_str(),argv[5]) != 0)
            throw std::runtime_error("sample checkpoint write failed");
    };
    while (int(v.size()) < count) {
        int s = 2 + generator() % (max_index-1), t = 2 + generator() % (max_index-1);
        int odds = (s%3 != 0) + (t%3 != 0);
        if (odds == 0 || odds%2 == parity) continue;
        mpz_class value = f[s] + f[t]*f[t];
        if (!seen.insert(value).second || !separated(value,v,cofactor)) continue;
        accepted.emplace_back(s,t);
        v.push_back(value);
        if (v.size()%512 == 0) {
            save();
            std::cerr << "parity " << parity << " verified " << v.size() << '\n';
        }
    }
    save();
    return 0;
}
