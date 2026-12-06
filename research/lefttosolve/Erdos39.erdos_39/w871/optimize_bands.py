"""Search for compatible common-ruler bands using their actual diameters."""

from math import inf

from sympy import nextprime

from band_rulers import greedy_seed, ruler, target


def best_bands(stop, seed_end):
    sizes = [target(j) for j in range(stop + 1)]
    seeds = greedy_seed(seed_end)
    cost = [inf] * (stop + 1)
    predecessor = [None] * (stop + 1)
    diameter = 0
    for j, seed in enumerate(seeds):
        diameter = max(diameter, seed[-1] - seed[0])
        cost[j] = diameter
        predecessor[j] = ("seed", j)
    for first in range(1, stop + 1):
        if cost[first - 1] == inf:
            continue
        indices = 0
        for last in range(first, stop + 1):
            indices += sizes[last]
            prime = int(nextprime(max(cost[first - 1], indices - 1, 2)))
            if sizes[first] >= 2 and (2 * sizes[first] - 3) * prime >= (1 << first):
                break
            offset = 0
            span = cost[first - 1]
            for j in range(first, last + 1):
                end = offset + sizes[j] - 1
                width = ruler(prime, end) - ruler(prime, offset)
                if width >= (1 << j):
                    break
                span = max(span, width)
                offset = end + 1
            else:
                if span < cost[last]:
                    cost[last] = span
                    predecessor[last] = (first, last, prime)
    j = max(j for j, value in enumerate(cost) if value < inf)
    bands = []
    while predecessor[j][0] != "seed":
        bands.append(predecessor[j])
        j = predecessor[j][0] - 1
    return j, list(reversed(bands))


if __name__ == "__main__":
    print(best_bands(160, 31))
