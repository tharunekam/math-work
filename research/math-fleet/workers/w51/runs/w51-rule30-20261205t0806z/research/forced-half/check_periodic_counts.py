"""Replay exact survivor cardinalities for every nonwhite word through period eleven."""
def replay():
    comparisons = words = equalities = 0
    for p in range(1, 12):
        for word in range(1, 1 << p):
            phases = [(word >> i) & 1 for i in range(p)]
            per_white = phases.count(0)
            white = 0
            for K in range(174):
                q, r = divmod(K, p)
                assert white == q * per_white + phases[:r].count(0)
                assert 1 << white == (1 << per_white) ** q * (1 << phases[:r].count(0))
                assert white + q <= K
                equalities += white + q == K
                comparisons += 1
                white += phases[r] == 0
            words += 1
    return dict(comparisons=comparisons, nonwhite_words=words, equality_in_phase_uniform_bound=equalities)


if __name__ == "__main__":
    print(replay())
