// Adapted from weighted_frontier.cc. Read cut, horizon, lookahead, seconds,
// seed, point count and the distinct initial points. Enforce all actual rows
// and single-row extendibility for the next lookahead rows.
#include <algorithm>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <limits>
#include <random>
#include <vector>

int main() {
    int cut, horizon, lookahead, seconds, initial_seed, point_count;
    if (!(std::cin >> cut >> horizon >> lookahead >> seconds >> initial_seed >> point_count) ||
        cut < 64 || horizon <= cut || lookahead < 0 ||
        static_cast<std::int64_t>(horizon) + lookahead > 2LL * cut || seconds <= 0 || point_count < 0) {
        std::cerr << "Expected 64 <= cut < horizon, horizon + lookahead <= 2*cut, and a positive time.\n";
        return 2;
    }
    const int size = horizon - cut;
    const int rows = size + lookahead;
    std::vector<int> low, original(size), seen(horizon);
    for (int i = 0; i < point_count; ++i) {
        int a;
        if (!(std::cin >> a) || a < 0 || a >= horizon || seen[a]) return 2;
        seen[a] = 1;
        if (a < cut) low.push_back(a);
        else original[a - cut] = 1;
    }
    std::mt19937 random(initial_seed);
    std::vector<std::vector<int>> row_columns(rows), column_rows(size);
    std::vector<int> lower(rows), upper(rows), old_counts(horizon + lookahead);
    for (int a : low) {
        for (int b : low) {
            if (a + b < horizon + lookahead) ++old_counts[a + b];
        }
    }
    for (int row = 0; row < rows; ++row) {
        const int n = cut + row;
        const int level = 31 - __builtin_clz(static_cast<unsigned int>(n + 1));
        const int width = 2 * static_cast<int>(std::ceil(std::sqrt(level)));
        // Above the horizon, each still-free summand can pair only with one
        // frozen low point. Its two orders give every even increment up to
        // 2*future on this row when considered by itself.
        int future = 0;
        if (n >= horizon) {
            for (int a : low) if (a <= n - horizon) ++future;
        }
        const int gap = 2 * level - width - old_counts[n] - 2 * future;
        lower[row] = (gap + 1) / 2;  // Negative lower bounds have the same effect as zero.
        const int headroom = 2 * level + width - old_counts[n];
        if (headroom < 0) return 1;
        upper[row] = headroom / 2;
        for (int a : low) {
            if (a <= row && row - a < size) {
                row_columns[row].push_back(row - a);
                column_rows[row - a].push_back(row);
            }
        }
        if (lower[row] > static_cast<int>(row_columns[row].size())) return 1;
    }
    auto error = [&](int row, int count) {
        return std::max({0, lower[row] - count, count - upper[row]});
    };

    auto best_bits = original;
    int best_loss = std::numeric_limits<int>::max();
    const auto start = std::chrono::steady_clock::now();
    std::int64_t flips = 0;
    const auto deadline = start + std::chrono::seconds(seconds);
    for (int restart = 0;; ++restart) {
        if (std::chrono::steady_clock::now() >= deadline) return 1;
        auto bits = restart % 5 ? best_bits : original;
        std::vector<int> counts(rows), weight(rows, 1), tabu_until(size);
        std::vector<int> add_cost(rows), remove_cost(rows), bad, bad_index(rows, -1);
        if (restart) {
            const unsigned int changes = 2 + random() % 10;
            for (unsigned int attempt = 0; attempt < changes; ++attempt) {
                const int j = random() % size;
                if (bits[j] || random() % 20 == 0) bits[j] ^= 1;
            }
        }
        for (int j = 0; j < size; ++j) {
            if (bits[j]) for (int row : column_rows[j]) ++counts[row];
        }
        auto update_cost = [&](int row) {
            const int value = counts[row];
            const int penalty = error(row, value);
            add_cost[row] = weight[row] * (error(row, value + 1) - penalty);
            remove_cost[row] = weight[row] * (error(row, value - 1) - penalty);
        };
        int loss = 0;
        for (int row = 0; row < rows; ++row) {
            const int penalty = error(row, counts[row]);
            loss += penalty;
            if (penalty) {
                bad_index[row] = static_cast<int>(bad.size());
                bad.push_back(row);
            }
            update_cost(row);
        }
        int restart_best = loss, last_improvement = 0;
        for (int step = 1; step < 30000; ++step) {
            if (loss < best_loss) {
                best_loss = loss;
                best_bits = bits;
                if (loss == 0) {
                    for (int a : low) std::cout << a << ' ';
                    for (int j = 0; j < size; ++j) if (bits[j]) std::cout << j + cut << ' ';
                    std::cout << '\n';
                    std::cerr << "success flips=" << flips << '\n';
                    return 0;
                }
            }
            if ((step & 255) == 0 && std::chrono::steady_clock::now() >= deadline) {
                std::cerr << "best violations=" << best_loss << " flips=" << flips << '\n';
                return 1;
            }
            if (bad.empty()) return 2;
            const int row = bad[random() % bad.size()];
            const bool add = counts[row] < lower[row];
            const bool noisy = random() % 100 < 4;
            const auto& candidates = row_columns[row];
            const auto& gradient = add ? add_cost : remove_cost;
            const int first = candidates.empty() ? 0 : random() % candidates.size();
            int choice = -1, best_score = std::numeric_limits<int>::max(), ties = 0;
            for (int offset = 0; offset < static_cast<int>(candidates.size()); ++offset) {
                const int j = candidates[(offset + first) % candidates.size()];
                if (bits[j] == add) continue;
                int score = 0;
                if (!noisy) {
                    for (int t : column_rows[j]) score += gradient[t];
                    if (tabu_until[j] > step) score += 5 + 3 * (tabu_until[j] - step);
                }
                if (score < best_score) {
                    choice = j;
                    best_score = score;
                    ties = 1;
                } else if (score == best_score && random() % ++ties == 0) {
                    choice = j;
                }
                if (noisy && random() % 5 == 0) break;
            }
            if (choice < 0) break;
            if (best_score >= 0 && random() % 5 == 0) {
                for (int t : bad) {
                    ++weight[t];
                    update_cost(t);
                }
            }
            bits[choice] ^= 1;
            const int delta = add ? 1 : -1;
            tabu_until[choice] = step + 4 + random() % 8;
            for (int t : column_rows[choice]) {
                const int old_penalty = error(t, counts[t]);
                counts[t] += delta;
                const int new_penalty = error(t, counts[t]);
                loss += new_penalty - old_penalty;
                if (!old_penalty && new_penalty) {
                    bad_index[t] = static_cast<int>(bad.size());
                    bad.push_back(t);
                } else if (old_penalty && !new_penalty) {
                    const int last = bad.back();
                    bad[bad_index[t]] = last;
                    bad_index[last] = bad_index[t];
                    bad.pop_back();
                    bad_index[t] = -1;
                }
                update_cost(t);
            }
            ++flips;
            if (loss < restart_best) {
                restart_best = loss;
                last_improvement = step;
            } else if (step - last_improvement > 5000) {
                break;
            }
        }
    }
}
