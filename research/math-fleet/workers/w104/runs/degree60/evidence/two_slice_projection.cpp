#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>

using U = uint32_t;
using V = uint64_t;
void check(bool condition, const char *message) {
    if (!condition) throw std::runtime_error(message);
}

struct Projection {
    U order;
    std::vector<uint8_t> allowed;
};

Projection load_projection(U degree, const char* path) {
    check(degree >= 2 && degree <= 25, "unsupported projection degree");
    const U order = (U(1) << degree) - 1;
    Projection filter{order, std::vector<uint8_t>(order)};
    std::ifstream file(path);
    check(file.is_open(), "missing projection census");
    std::string line;
    check(bool(std::getline(file, line)), "empty projection census");
    while (std::getline(file, line)) {
        std::istringstream row(line);
        std::string exponent, length, delta;
        std::getline(row, exponent, ',');
        std::getline(row, length, ',');
        std::getline(row, delta, ',');
        if (delta != "2" && delta != "4") continue;
        U d = std::stoul(exponent);
        check(d > 0 && d < order, "invalid projection exponent");
        for (U j = 0; j < degree; ++j) {
            filter.allowed[d] = true;
            d = (d << 1) % order;
        }
    }
    return filter;
}

int main(int argc, char **argv) {
    check(argc >= 4 && (argc - 4) % 2 == 0,
          "usage: two_slice degree low_bits subfield.csv [projection_degree census.csv]...");
    const auto m = std::stoul(argv[1]);
    check(m >= 2 && m <= 24, "degree range");
    const U q = U(1) << m, a = q - 1, h = q + 1;
    std::vector<Projection> projections;
    for (int i = 4; i < argc; i += 2) {
        const U degree = std::stoul(argv[i]);
        check(degree && (2 * m) % degree == 0, "projection is not a subfield");
        projections.push_back(load_projection(degree, argv[i + 1]));
    }
    V rejected_by_projection = 0;
    const U polynomial = q | U(std::stoul(argv[2], nullptr, 0));
    std::vector<U> exp(2 * a), log(q, q);
    U p = 1;
    for (U i = 0; i < a; ++i) {
        check(p && log[p] == q, "nonprimitive base polynomial");
        log[p] = i;
        exp[i] = exp[i + a] = p;
        p <<= 1;
        if (p & q) p ^= polynomial;
    }
    check(p == 1, "base cycle incomplete");
    auto mul = [&](U x, U y) -> U { return x && y ? exp[log[x] + log[y]] : 0; };
    auto power = [&](U x, U s) -> U { return x ? exp[V(log[x]) * s % a] : 0; };

    // Dickson recursion t[j] = z^j + z^(-j), for a generator z of order q+1.
    // Exactly q/2 distinct nonzero entries followed by reflection certifies the order.
    std::vector<U> torus_log(h), used(q);
    U generator_trace = 0;
    for (U c = 1; c < q && !generator_trace; ++c) {
        U prev = 0, cur = c;
        bool ok = true;
        for (U j = 1; j < h; ++j) {
            if (!cur || (j <= q / 2 && used[cur] == c)) { ok = false; break; }
            if (j <= q / 2) used[cur] = c;
            else if (torus_log[h - j] != log[cur]) { ok = false; break; }
            torus_log[j] = log[cur];
            U next = mul(c, cur) ^ prev;
            prev = cur;
            cur = next;
        }
        if (ok && !cur && prev == c) generator_trace = c;
    }
    check(generator_trace, "no norm-one generator found");
    std::cerr << "m=" << m << " trace of chosen torus generator=" << generator_trace << '\n';

    std::ifstream input(argv[3]);
    std::string line;
    std::getline(input, line);
    std::vector<U> residues;
    while (std::getline(input, line)) {
        std::istringstream row(line);
        std::string field;
        std::getline(row, field, ',');
        U s = std::stoul(field);
        std::getline(row, field, ',');
        std::getline(row, field, ',');
        if (field == "2" || field == "4") residues.push_back(s);
    }
    check(!residues.empty(), "empty list of surviving base residues");
    std::vector<U> base_first(q), base_second(q), stamp(q), first(q), second(q), denom(q / 2 + 1);
    V processed = 0, survived = 0, tested = 0;
    std::cout << "subfield,torus,verdict,output_square_log,witness1,witness2,witness3\n";
    for (U s : residues) {
        std::fill(base_first.begin(), base_first.end(), q);
        std::fill(base_second.begin(), base_second.end(), q);
        std::fill(stamp.begin(), stamp.end(), 0);
        for (U x = 0; x < q; x += 2) {
            U b = power(x, s) ^ power(x ^ 1, s);
            check(b, "zero derivative for a unit");
            U key = (2 * log[b]) % a;
            if (base_first[key] == q) base_first[key] = x;
            else {
                check(base_second[key] == q, "bad base survivor");
                base_second[key] = x;
            }
        }
        for (U j = 1; j <= q / 2; ++j) denom[j] = a - (V(s) * torus_log[j] % a);
        for (U r = 1; r <= q / 2; ++r) {
            if (std::gcd(r, h) != 1) continue;
            if (!projections.empty()) {
                const V d = s + V(a) * (V((r + h - s) % h) * (q / 2) % h);
                check(d % a == s && d % h == r, "CRT exponent reconstruction");
                if (std::any_of(projections.begin(), projections.end(), [&](const Projection& f) {
                    return !f.allowed[d % f.order];
                })) {
                    ++rejected_by_projection;
                    continue;
                }
            }
            ++processed;
            bool found = false;
            U jr = 0;
            for (U j = 1; j <= q / 2; ++j) {
                ++tested;
                jr += r;
                if (jr >= h) jr -= h;
                U key = denom[j] + torus_log[jr];
                if (key >= a) key -= a;
                if (stamp[key] != r) {
                    stamp[key] = r;
                    first[key] = base_first[key];
                    second[key] = base_second[key];
                }
                // Coordinates below q are even base inputs. A coordinate q+j
                // denotes the trace-one pair with ratio z^j or z^(-j).
                if (first[key] == q) first[key] = q + j;
                else if (second[key] == q) second[key] = q + j;
                else {
                    std::cout << s << ',' << r << ",6," << key << ',' << first[key]
                              << ',' << second[key] << ',' << q + j << '\n';
                    found = true;
                    break;
                }
            }
            if (!found) {
                ++survived;
                std::cout << s << ',' << r << ",survives,,,,\n";
            }
        }
    }
    if (!projections.empty()) std::cerr << "proper-subfield exclusions=" << rejected_by_projection << '\n';
    std::cerr << "normalized candidates=" << processed << " survive=" << survived
              << " trace-one pairs tested=" << tested << '\n';
}
