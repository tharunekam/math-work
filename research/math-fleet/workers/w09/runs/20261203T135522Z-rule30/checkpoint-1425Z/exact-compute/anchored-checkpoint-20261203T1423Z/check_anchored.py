"""Check left extensions of centered row patches in the existing age range."""

import json


RADIUS = 20
STOP = 65540
FIT = 4095


def sample():
    row = 1
    mask = (1 << (2*RADIUS+1)) - 1
    patches = []
    centers = []
    for age in range(STOP+1):
        centered = row >> (age-RADIUS) if age >= RADIUS else row << (RADIUS-age)
        patches.append(centered & mask)
        centers.append((row >> age) & 1)
        row = (row << 2) ^ ((row << 1) | row)
    return patches, centers


def inner(p, m):
    return (p >> (RADIUS-m+1)) & ((1 << (2*m)) - 1)


def west(p, m):
    return (p >> (RADIUS-m)) & 1


def all_witnesses(patches, centers, stop):
    witnesses = {}
    for m in range(1, RADIUS+1):
        seen = {}
        first = None
        for t, row in enumerate(patches[:stop+1]):
            key = inner(row, m)
            w = west(row, m)
            if key not in seen:
                seen[key] = (t, w)
            elif first is None:
                s, earlier = seen[key]
                if earlier != w:
                    assert centers[s:s+m] == centers[t:t+m]
                    assert centers[s+m] != centers[t+m]
                    first = {"s": s, "t": t, "west_values": [earlier, w],
                             "common_inner_word_west_to_east":
                                 "".join(str((key >> i) & 1) for i in range(2*m))}
        if len(seen) == stop+1:
            # Larger anchored patches include this distinct inner window.
            return {"last_age": stop, "witnesses": witnesses, "all_windows_distinct_at_m": m,
                    "number_of_distinct_windows": len(seen)}
        witnesses[m] = first
    raise ValueError("The fixed-radius search failed to bound the attainable set.")


def pair_depth(x, y, distinct_depth):
    mask = x ^ y
    for m in range(1, distinct_depth+1):
        if inner(mask, m):
            return None
        if west(mask, m):
            return m
    raise ValueError("Pair agrees beyond the proved distinctness cutoff.")


def family_checks(patches, distinct_depth):
    def depth(s, t):
        return pair_depth(patches[s], patches[t], distinct_depth)

    dyadic = {k: depth(1 << k, 2 << k) for k in range(16)}
    lag46 = {}
    for lo, hi in [(0, FIT), (FIT+1, STOP)]:
        first_by_m = {}
        for s in range(lo, hi-46+1):
            t = s+46
            m = depth(s, t)
            if m is not None:
                first_by_m.setdefault(m, [s, t])
        lag46[f"{lo}..{hi}"] = first_by_m
    return {"dyadic_adjacent_powers": dyadic, "lag_46_split_by_both_ages": lag46}


if __name__ == "__main__":
    patches, centers = sample()
    fit = all_witnesses(patches, centers, FIT)
    full = all_witnesses(patches, centers, STOP)
    print(json.dumps({"early_prefix": fit, "full_prefix": full,
                      "families": family_checks(patches, full["all_windows_distinct_at_m"])},
                     indent=2))
