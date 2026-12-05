// Jeroslow-Wang-style score adapted to red separation edges and short blue rows.
int weighted_pivot(const State& state, const RowIds& open,
                   const Points& free, const Graph& graph, int incumbent) {
    std::array<Word, board> weight{};
    Points closest{};
    int minimum = 16;
    for (int id : open) {
        const Points choices = eligible(rows[id], state);
        const int size = population(choices);
        if (size < minimum) { minimum = size; closest = choices; }
        if (size < 2 || size > 10) continue;
        const Word gain = Word{1} << (10-size);
        visit_points(choices, [&](int p) { weight[p] += gain; });
    }
    const bool near_only = std::getenv("THREE_PIVOT_NEAR") != nullptr;
    const Points& candidates = near_only ? closest : free;
    Word best = 0;
    visit_points(candidates, [&](int p) {
        if (!weight[p]) return;
        Word companions = 0;
        Points forbidden{};
        for (int k=0; k<blocks; ++k) forbidden[k] = graph[p][k] & free[k];
        visit_points(forbidden, [&](int q) { companions += weight[q]; });
        const Word score = weight[p]*(1+companions);
        if (score > best) { best=score; incumbent=p; }
    });
    return incumbent;
}
