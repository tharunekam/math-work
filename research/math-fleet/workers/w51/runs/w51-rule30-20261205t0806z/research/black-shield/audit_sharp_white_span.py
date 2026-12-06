"""Independent scalar and cyclic-word replay of the sharpened sparse-white bound."""
import json


def cost(j):
    return 7 * j - j // 5 + 2


def replay():
    offsets = [10 * (d + cost(d // 4 + 1)) - 27 * d for d in range(10001)]
    assert max(offsets) == 96 and offsets.index(96) == 12
    bounds = []
    spans = []
    before = prior = 0
    for k in range(251):
        assert k < 3 or before < prior
        assert 10**k * (17 * before + 96) <= 96 * 27**k
        spans.append(before)
        if k <= 12 or k in (50, 100, 250):
            bounds.append(dict(white_phases=k, sharp_span=str(before), sponsor_span=str(prior)))
        before += cost(before // 4 + 1)
        prior += 7 * (prior // 4 + 1) + 2
    words = phases = missed = pairs = 0
    for p in range(1, 15):
        for word in range((1 << p) - 1):
            white = [i for i in range(p) if not ((word >> i) & 1)]
            gaps = [(t + p - white[i-1] - 1) % p for i, t in enumerate(white)]
            for v in white:
                covered = False
                for i, t in enumerate(white):
                    d = (v + p - t) % p
                    covered |= gaps[i] >= cost(d // 4 + 1)
                    pairs += 1
                if not covered:
                    assert p <= spans[len(white)]
                    missed += 1
                phases += 1
            words += 1
    return dict(scalar_inputs=len(offsets), largest_step_offset=max(offsets),
                first_input_attaining_offset=offsets.index(max(offsets)), all_recursions_checked_through=250,
                bounds=bounds, cyclic_check=dict(max_period=14, cyclic_words=words,
                white_phases=phases, uncovered_phases=missed, phase_pairs=pairs))


if __name__ == "__main__":
    print(json.dumps(replay(), indent=2))
