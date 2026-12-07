#include <algorithm>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <vector>

class SidonBuilder {
public:
    explicit SidonBuilder(int limit) : sums((2LL * limit) / 64 + 1) {}

    bool insert(int x) {
        if (occupied(2 * x)) return false;
        for (int y : marks) {
            if (occupied(x + y)) return false;
        }
        for (int y : marks) record(x + y);
        record(2 * x);
        marks.push_back(x);
        return true;
    }

    std::vector<int> marks;

private:
    std::vector<std::uint64_t> sums;
    bool occupied(int n) const { return (sums[n / 64] >> (n % 64)) & 1U; }
    void record(int n) { sums[n / 64] |= std::uint64_t{1} << (n % 64); }
};

int main(int argc, char** argv) {
    if (argc != 2) return 2;
    std::ifstream input(argv[1]);
    int horizon, prime, generator, multiplier, rotation, limit;
    if (!(input >> horizon >> prime >> generator >> multiplier >> rotation >> limit)) return 2;
    const int max_int = std::numeric_limits<int>::max();
    if (horizon < 0 || horizon >= std::numeric_limits<std::size_t>::digits - 1 ||
        prime < 2 || std::int64_t(prime) * prime > max_int / 2 ||
        generator < 1 || generator >= prime || limit < 0 || limit > max_int / 2) return 2;
    const int period = prime * (prime - 1);
    if (multiplier < 0 || multiplier >= period || rotation < 0 || rotation >= period) return 2;

    SidonBuilder ruler(limit);
    int x;
    while (input >> x) {
        if (x < 0 || x > limit || !ruler.insert(x)) {
            throw std::logic_error("incompatible exceptional marks");
        }
    }
    if (!input.eof()) return 2;

    std::vector<int> residues;
    int power = 1;
    for (int i = 0; i < prime - 1; ++i) {
        const int crt = i + (prime - 1) * ((i - power + prime) % prime);
        const int scaled = (std::int64_t(crt) * multiplier) % period;
        residues.push_back((scaled - rotation + period) % period);
        power = power * generator % prime;
    }
    std::sort(residues.begin(), residues.end());

    std::vector<bool> used(residues.size(), false);
    for (int shift = 0; shift <= limit; shift += period) {
        for (std::size_t i = 0; i < residues.size(); ++i) {
            const int value = shift + residues[i];
            if (value > limit) break;
            if (!used[i] && ruler.insert(value)) used[i] = true;
        }
    }
    std::sort(ruler.marks.begin(), ruler.marks.end());
    const std::size_t required = (std::size_t{1} << horizon) + 1;
    if (ruler.marks.size() < required) throw std::logic_error("insufficient marks");
    for (std::size_t i = 0; i < required; ++i) std::cout << ruler.marks[i] << '\n';
}
