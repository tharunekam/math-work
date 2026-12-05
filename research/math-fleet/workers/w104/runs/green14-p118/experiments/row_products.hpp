// Combine red witnesses from three distinct, currently unhit progressions.
// A proper three-term progression or a proved graph edge forbids a simultaneous choice.
bool infer_three_rows(const Points& first, const Points& second, const Points& third,
                      const Points& free, const Graph& graph, Points& blue,
                      PairCounts& count) {
    Points blocked = free;
    bool compatible = false;
    visit_points(first, [&](int a) {
        if (compatible && !population(blocked)) return;
        visit_points(second, [&](int b) {
            if (has(graph[a], b) || (compatible && !population(blocked))) return;
            visit_points(third, [&](int c) {
                if (has(graph[a], c) || has(graph[b], c) || has(completes[a][b], c)) return;
                compatible = true;
                ++count.tuples;
                for (int k=0; k<blocks; ++k) {
                    const Word with_vertex = graph[a][k] | graph[b][k] | graph[c][k];
                    const Word with_pair = completes[a][b][k] | completes[a][c][k] | completes[b][c][k];
                    blocked[k] &= with_vertex | with_pair;
                }
            });
        });
    });
    if (!compatible) {
        ++count.product_conflicts;
        return false;
    }
    for (int k=0; k<blocks; ++k) {
        count.product_forces += std::popcount(blocked[k] & ~blue[k]);
        blue[k] |= blocked[k];
    }
    return true;
}
