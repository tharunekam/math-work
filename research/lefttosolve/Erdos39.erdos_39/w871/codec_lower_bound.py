"""Check the exact dyadic decoder class count and the rounded envelope bound."""


def decoded_class(larger, smaller):
    return larger + smaller, min(larger.bit_length(), smaller.bit_length()) - 1


def verify_cutoff(level, exhaustive_through=9):
    cutoff = 1 << level
    witnessed = set()
    for label in range(level):
        base = 1 << label
        for total in range(2 * base, cutoff + 2 * base - 1):
            if total <= cutoff + base - 1:
                larger, smaller = total - base, base
            else:
                larger, smaller = cutoff - 1, total - (cutoff - 1)
            assert 0 < smaller <= larger < cutoff
            recovered = decoded_class(larger, smaller)
            assert recovered == (total, label) and recovered not in witnessed
            witnessed.add(recovered)

    classes = level * (cutoff - 1)
    assert len(witnessed) == classes
    assert (cutoff, level - 1) in witnessed
    assert (2 * cutoff - 2, level - 1) in witnessed
    if level <= exhaustive_through:
        actual = {
            decoded_class(larger, smaller)
            for larger in range(1, cutoff)
            for smaller in range(1, larger + 1)
        }
        assert actual == witnessed

    max_lower_bound = classes // 2
    top_scale = cutoff // 2
    assert max_lower_bound == level * top_scale - (level + 1) // 2
    assert 2 * max_lower_bound + 1 >= classes > 2 * (max_lower_bound - 1) + 1
    integer_envelope = (max_lower_bound + top_scale - 1) // top_scale
    assert integer_envelope == (level if level >= 2 else 0)
    return classes


if __name__ == '__main__':
    counts = [verify_cutoff(level) for level in range(1, 14)]
    print(f'Checked {sum(counts):,} representative pairs for L = 1 through 13.')
    print('Exhaustive input-pair class equality checked through L = 9.')
    print('Integer maximum-codeword and envelope bounds checked at every cutoff.')
