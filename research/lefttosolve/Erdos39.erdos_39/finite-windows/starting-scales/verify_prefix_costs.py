"""Exact Sidon block and prefix costs, checked independently with unordered sums."""
import itertools
import json


def sidon_by_sums(values):
    sums = [x + y for i, x in enumerate(values) for y in values[i:]]
    return len(set(sums)) == len(sums)


def generate_sidon(limit, initial=(), differences=frozenset()):
    yield initial
    for value in range(initial[-1] + 1 if initial else 1, limit + 1):
        new = {value - old for old in initial}
        if new.isdisjoint(differences):
            yield from generate_sidon(limit, initial + (value,), differences | new)


def verify(limit=25):
    small = {a for r in range(17) for a in itertools.combinations(range(1, 17), r)
             if sidon_by_sums(a)}
    assert small == set(generate_sidon(16))
    count = blocks = windows = 0
    for a in generate_sidon(limit):
        count += 1
        assert sidon_by_sums(a)
        for h in range(1, limit + 1):
            # Only the prefix through h² enters the bound; unused high blocks are zero.
            b = [0] * h
            for n in a:
                if n <= h * h:
                    b[(n - 1) // h] += 1
            mass = sum(b)
            eng = sum(x * x for x in b)
            assert eng <= mass + 2 * (h - 1) <= 4 * h
            blocks += 1
            j = 0
            moment = 0
            entries = []
            previous = 0
            while 4 ** j <= h:
                occ = sum(b[:4 ** j])
                assert occ == sum(n <= h * 4 ** j for n in a)
                entries.append(occ)
                newly = b[previous:4 ** j]
                assert sum(newly)**2 <= 4**j * sum(x*x for x in newly)
                moment = 4 * moment + occ * occ
                assert moment == sum(4**(j-i) * x*x for i, x in enumerate(entries))
                assert moment + occ*occ <= 4**(j+1) * sum(x*x for x in b[:4**j])
                assert moment <= 16 * h * 4**j
                previous = 4 ** j
                windows += 1
                j += 1
    return dict(positive_site_limit=limit, sidon_sets=count, block_partitions=blocks,
                dyadic_prefixes=windows, independent_subset_masks=2**16,
                independently_identified_sidon_subsets_at_16=len(small))


if __name__ == '__main__':
    print(json.dumps(verify(), indent=2))
