// Enumerate a disjoint prefix of the increasing 139-cell red positions.
// Input clauses use reversed local coordinates encoded as signed (index + 1).
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <sstream>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

constexpr int N = 139;

class Census {
public:
    Census(const std::string &path, int rank, std::uint64_t budget,
           std::vector<int> prefix)
        : rank_(rank), budget_(budget), prefix_(std::move(prefix)), chosen_(rank) {
        std::ifstream input(path);
        if (!input) throw std::runtime_error("cannot read projected clauses");
        for (std::string line; std::getline(input, line);) {
            std::istringstream row(line);
            std::vector<int> literals;
            int x;
            while (row >> x && x != 0) literals.push_back(x);
            if (literals.empty()) throw std::runtime_error("empty row");
            bool positive = literals.front() > 0;
            for (int &v : literals) {
                if ((v > 0) != positive || std::abs(v) > N) throw std::runtime_error("invalid row");
                v = std::abs(v) - 1;
            }
            std::sort(literals.begin(), literals.end());
            if (positive) {
                int index = static_cast<int>(last_.size());
                for (int v : literals) occurs_[v].push_back(index);
                last_.push_back(literals.back());
                ++due_[literals.back()];
                if (literals.size() == 1) required_.push_back(literals.front());
            } else if (literals.size() == 1) blue_[literals[0]] = true;
            else if (literals.size() == 2) pairs_[literals[0]].push_back(literals[1]);
            else if (literals.size() == 3) next_[N * literals[0] + literals[1]].push_back(literals[2]);
            else throw std::runtime_error("invalid negative arity");
        }
        hits_.assign(last_.size(), 0);
        missing_ = static_cast<int>(last_.size());
        std::sort(required_.begin(), required_.end());
        required_.erase(std::unique(required_.begin(), required_.end()), required_.end());
    }

    bool run() {
        visit(-1, 0, 0, 0);
        std::cerr << nodes_ << " " << models_ << " " << (stopped_ ? 0 : 1) << "\n";
        return !stopped_;
    }

private:
    int rank_;
    std::uint64_t budget_, nodes_ = 0, models_ = 0;
    bool stopped_ = false;
    std::vector<int> prefix_, chosen_, last_, hits_, required_;
    std::array<int, N + 1> due_{};
    std::array<int, N> blocked_{};
    std::array<bool, N> blue_{};
    std::array<std::vector<int>, N> occurs_, pairs_;
    std::array<std::vector<int>, N*N> next_;
    int missing_{};
    const std::vector<std::pair<int,int>> bounds_{
        {1,17},{2,34},{3,51},{4,68},{5,69},{6,86},{7,103},{8,120},
        {4,62},{6,85},{8,102},{9,119},{10,136}
    };

    void visit(int previous, int rank, int first_due, std::size_t required_index) {
        if (stopped_) return;
        if (++nodes_ > budget_) { stopped_ = true; return; }
        if (rank == rank_) {
            if (missing_ == 0 && required_index == required_.size()) {
                ++models_;
                for (int i = rank-1; i >= 0; --i) std::cout << (277 - 2*chosen_[i]) << " ";
                std::cout << "\n";
            }
            return;
        }
        while (first_due < N && due_[first_due] == 0) ++first_due;
        int low = std::max(previous+1, N - 17*(rank_ - rank));
        int high = std::min({N-1, previous+17, first_due});
        if (required_index < required_.size()) high = std::min(high, required_[required_index]);
        for (auto [reds,width] : bounds_) {
            int earlier = rank - reds;
            if (earlier >= -1) high = std::min(high, (earlier == -1 ? -1 : chosen_[earlier]) + width);
            if (rank_ - rank == reds) low = std::max(low, N-width);
        }
        if (rank < static_cast<int>(prefix_.size())) {
            low = std::max(low, prefix_[rank]); high = std::min(high, prefix_[rank]);
        }
        for (int x=low; x<=high && !stopped_; ++x) {
            if (blue_[x] || blocked_[x]) continue;
            for (int j : occurs_[x]) if (hits_[j]++ == 0) { --due_[last_[j]]; --missing_; }
            for (int y : pairs_[x]) ++blocked_[y];
            for (int t=0; t<rank; ++t) for (int y : next_[N*chosen_[t]+x]) ++blocked_[y];
            chosen_[rank] = x;
            visit(x,rank+1,first_due,required_index +
                  (required_index < required_.size() && x == required_[required_index]));
            for (int j : occurs_[x]) if (--hits_[j] == 0) { ++due_[last_[j]]; ++missing_; }
            for (int y : pairs_[x]) --blocked_[y];
            for (int t=0; t<rank; ++t) for (int y : next_[N*chosen_[t]+x]) --blocked_[y];
        }
    }
};

int main(int argc,char **argv) {
    if (argc < 5) return 2;
    std::vector<int> prefix;
    for (int i=4; i<argc; ++i) prefix.push_back(std::stoi(argv[i]));
    auto enumerator = new Census(argv[1],std::stoi(argv[2]),std::stoull(argv[3]),prefix);
    return enumerator->run() ? 0 : 3;
}
