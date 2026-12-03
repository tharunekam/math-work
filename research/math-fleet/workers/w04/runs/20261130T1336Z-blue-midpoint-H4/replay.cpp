// Check a preorder split stream against the literal 218-cell AP conditions.
// This checker uses red-pair geometry and enumerates blue progressions through
// each newly blue cell. It uses neither the producer's CNF nor its heuristic.
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

constexpr int n = 218;
using Assignment = std::array<signed char, n>;
using Progression = std::array<int, 15>;
std::array<std::vector<Progression>, n> incident;
std::ifstream certificate;
std::uint64_t splits = 0, leaves = 0;
int maximum_depth = 0;

struct State {
    Assignment cell{};
    std::vector<int> red;
};

bool assign(State& state, int cell, int sign, std::vector<int>& queue) {
    if (state.cell[cell]) return state.cell[cell] == sign;
    state.cell[cell] = static_cast<signed char>(sign);
    queue.push_back(cell);
    if (sign > 0) state.red.push_back(cell);
    return true;
}

bool force_blue(State& state, int cell, std::vector<int>& queue) {
    return cell < 0 || cell >= n || assign(state, cell, -1, queue);
}

bool propagate(State& state, std::vector<int>& queue) {
    for (std::size_t i = 0; i < queue.size(); ++i) {
        int x = queue[i];
        if (state.cell[x] > 0) {
            for (int y : state.red) {
                if (x == y) continue;
                if (!force_blue(state, 2*x-y, queue) ||
                    !force_blue(state, 2*y-x, queue) ||
                    ((x+y)%2 == 0 && !force_blue(state, (x+y)/2, queue))) return false;
            }
        } else {
            for (const Progression& ap : incident[x]) {
                int sole = -1;
                bool multiple_or_red = false;
                for (int y : ap) {
                    if (state.cell[y] > 0 || (state.cell[y] == 0 && sole != -1)) {
                        multiple_or_red = true;
                        break;
                    }
                    if (!state.cell[y]) sole = y;
                }
                if (multiple_or_red) continue;
                if (sole == -1 || !assign(state, sole, 1, queue)) return false;
            }
        }
    }
    return true;
}

void check(State state, std::vector<int> queue, int depth) {
    maximum_depth = std::max(maximum_depth, depth);
    if (!propagate(state, queue)) {
        ++leaves;
        return;
    }
    int byte = certificate.get();
    if (byte < 1 || byte > n || state.cell[byte-1]) {
        throw std::runtime_error("missing or invalid split variable");
    }
    ++splits;
    for (int sign : {1, -1}) {
        State child = state;
        std::vector<int> next;
        assign(child, byte-1, sign, next);
        check(std::move(child), std::move(next), depth+1);
    }
}

int main(int argc, char** argv) {
    if (argc != 3) return 2;
    int p = std::stoi(argv[1]);
    if (p != 117 && p != 118) return 2;
    certificate.open(argv[2], std::ios::binary);
    if (!certificate) return 2;
    // Index each positive-length progression by every one of its 15 cells.
    for (int d = 1; 14*d < n; ++d) {
        for (int a = 0; a+14*d < n; ++a) {
            Progression ap;
            for (int j=0; j<15; ++j) ap[j] = a+j*d;
            for (int y : ap) incident[y].push_back(ap);
        }
    }
    State initial;
    std::vector<int> queue;
    assign(initial, p, 1, queue);
    assign(initial, 217, 1, queue);
    for (int y=108; y<p; ++y) assign(initial, y, -1, queue);
    try {
        check(std::move(initial), std::move(queue), 0);
        if (certificate.peek() != std::char_traits<char>::eof()) {
            throw std::runtime_error("unused certificate suffix");
        }
    } catch (const std::exception& e) {
        std::cerr << e.what() << '\n';
        return 1;
    }
    std::cout << "{\"first_red\":" << p << ",\"splits\":" << splits
              << ",\"conflict_leaves\":" << leaves << ",\"max_depth\":" << maximum_depth << "}\n";
}
