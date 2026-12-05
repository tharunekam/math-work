#include "quotient_index.hpp"
#include <map>
#include <tuple>
#include <array>

int main(int argc, char **argv) {
    for (int arg = 1; arg < argc; ++arg) {
        int n = std::stoi(argv[arg]);
        if (n < 4 || n % 2) throw std::runtime_error("requires an even modulus at least 4");
        Quotient graph(n);
        uint32_t size = graph.size();
        std::vector<int> lower_left;
        for (int a = 0; a < n; ++a) {
            for (int c = 0; c < n; ++c) {
                int col = a*n+c, neg = residue(-a,n)*n + residue(-c,n);
                if (col < neg && std::gcd(std::gcd(a,c),n)==1) lower_left.push_back(c);
            }
        }
        if (lower_left.size()*n != size) throw std::runtime_error("column count mismatch");
        auto forward = [n](uint32_t v) { return (v + 1) % n ? v + 1 : v + 1 - n; };
        auto back = [n](uint32_t v) { return v % n ? v - 1 : v + n - 1; };
        std::vector<unsigned char> distance(size, 255);
        std::vector<uint32_t> queue;
        queue.reserve(size);
        uint32_t identity = graph.identity();
        distance[identity] = 0;
        queue.push_back(identity);
        for (size_t q = 0; q < queue.size(); ++q) {
            auto v = queue[q];
            for (auto w : {forward(v), back(v), graph.rotation_neighbor(v/n, v%n)}) {
                if (distance[w] == 255) {
                    if (distance[v] >= 254) throw std::runtime_error("distance overflow");
                    distance[w] = distance[v]+1;
                    queue.push_back(w);
                }
            }
        }
        if (queue.size() != size) throw std::runtime_error("unreached matrix");
        std::map<std::pair<int,int>,std::array<int,3>> counts;
        for (uint32_t v = 0; v < size; ++v) {
            int d = distance[v], left = distance[back(v)], right = distance[forward(v)];
            if (std::abs(left-d) != 1 || std::abs(right-d) != 1)
                throw std::runtime_error("parity or distance invariant failed");
            int c = lower_left.at(v/n);
            int sheet = std::min(c, n-c);
            auto &row = counts[{sheet,d}];
            ++row[0];
            row[1] += left>d && right>d;
            row[2] += left<d && right<d;
        }
        for (const auto &[key, value] : counts)
            std::cout << n << ' ' << key.first << ' ' << key.second << ' ' << value[0]
                      << ' ' << value[1] << ' ' << value[2] << '\n';
    }
}
