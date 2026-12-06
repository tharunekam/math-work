"""Compare exact finite residue targets and the additive period map to scalar Rule 30."""
import json


def driver(p, z, t):
    return z >> (t % p) & 1


def driven(n, b):
    return (n >> 1) ^ (n | (2*n+b))


def target(p, z, r):
    for j in range(p):
        b = driver(p, z, j)
        if b and r & 1 == driver(p, z, j+1):
            return True
        r = driven(r, b)
    return False


def replay():
    catalogue = {}
    words = rows = survivors = 0
    for p in range(1, 11):
        for z in range(1, 1 << p):
            table = [target(p, z, r) for r in range(1 << p)]
            remaining = table.count(False)
            assert remaining == 1 << (p-z.bit_count())
            words += 1
            rows += len(table)
            survivors += remaining
            if p <= 7:
                catalogue[p,z] = table
    comparisons = ticks = largest = 0
    maximum = None
    for (p, z), table in catalogue.items():
        for n in range(128):
            x = n
            for first in range(64):
                b = driver(p,z,first)
                if b and x & 1 == driver(p,z,first+1):
                    break
                x = driven(x,b)
            else:
                raise AssertionError((p,z,n,"sample horizon"))
            y, k = n, 0
            while not table[y % (1 << p)]:
                for j in range(p):
                    y = driven(y,0) ^ (driver(p,z,j) & driver(p,z,j+1))
                    ticks += 1
                k += 1
                assert k <= first//p
            assert k == first//p
            comparisons += 1
            if k > largest:
                largest, maximum = k, dict(p=p,z=z,n=n,first=first)
    return dict(max_catalogue_period=10, nonzero_encoded_words=words, finite_residues_tested=rows,
                total_surviving_residues=survivors, each_survivor_count_equals_two_to_white_phases=True,
                first_escape_comparisons=comparisons, interperiod_additive_ticks=ticks,
                maximum_sampled_block_index=largest, first_maximum_example=maximum, root_proved=False)


if __name__ == "__main__":
    print(json.dumps(replay(), indent=2))
