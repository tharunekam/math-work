// Each shard tests disjoint right-anchor tuples, conditioned on earlier rows.
// The companion merger verifies coverage before asserting any new bound.
#define FOUR_TERM_SEARCH_LIBRARY
#include "upper-v1.cpp"


int main(int argc, char** argv) {
    if (argc != 5) return 2;
    const int shard = std::stoi(argv[2]);
    const int shards = std::stoi(argv[3]);
    const int limit = std::stoi(argv[4]);
    if (shard < 0 || shard >= shards || limit < 1 || limit > MAX) return 2;
    std::ifstream file(argv[1]);
    Row prior{};
    std::cout << "n\tbound\tshard\tshards\ttotal\tchecked\tcounterexamples\tnodes\n";
    for (int n = 1; n <= limit; ++n) {
        int index, bound;
        if (!(file >> index >> bound) || index != n || (n == 1 && bound != 1) ||
            bound < prior[n-1] || bound > prior[n-1] + 1) return 2;
        std::vector<Mask> tuples;
        U64 checked = 0, nodes = 0, solutions = 0;
        if (bound == prior[n-1]) {
            Search base(n, bound + 1, prior, 6);
            base.positions[base.k-1] = n-1;
            base.right_jobs(base.k-2, bit(n-1), tuples);
            const auto total = static_cast<std::int64_t>(tuples.size());
            #pragma omp parallel for schedule(dynamic,1) reduction(+:checked,nodes,solutions)
            for (std::int64_t i = shard; i < total; i += shards) {
                Search run = base;
                run.solve(tuples[i]);
                checked += run.stats.jobs;
                nodes += run.stats.nodes;
                solutions += run.stats.solutions;
            }
        }
        std::cout << n << '\t' << bound << '\t' << shard << '\t' << shards
                  << '\t' << tuples.size() << '\t' << checked << '\t' << solutions
                  << '\t' << nodes << std::endl;
        if (solutions) return 1;
        prior[n] = bound;
    }
    return 0;
}
