"""Explicit length-independent constructions in the finite synchronous model.

These are constructive finite-profile lemmas, not an Erdos592 solution.
See GLUING.md for proofs and exact interface/causality limitations.
"""
from itertools import product
from random import Random

PAIRS = ((0, 1), (0, 2), (1, 2))
ROLES = (((0, 0), (1, 0)), ((0, 1), (2, 0)), ((1, 1), (2, 1)))


def verify_profiles(profiles, height, schedule):
    """Reconstruct cuts and every owner-role LCA profile independently."""
    ends = [len(x) + len(y) + 2 for x, y in profiles]
    assert all(len(x) == len(y) + 1 for x, y in profiles)
    clocks = [0, 0, 0]
    owners = [[], [], []]
    for step, (owner, mask, gap) in enumerate(schedule):
        assert owner in (0, 1, 2) and mask in (1, 2, 3)
        assert gap == 0 if not owners[owner] else 1 <= gap <= height
        c_done = clocks[1] == ends[1] and clocks[2] == ends[2]
        for local, (pair, side) in enumerate(ROLES[owner]):
            a, b = PAIRS[pair]
            turn = (a if clocks[pair] % 2 == 0 else b) if clocks[pair] < ends[pair] else (
                a if b == 2 and c_done else b)
            assert owner == turn, (step, 'wrong turn', owner, clocks)
            if mask & (1 << local):
                assert clocks[pair] < ends[pair] and clocks[pair] % 2 == side
        owners[owner].append((mask, gap))
        for local, (pair, _) in enumerate(ROLES[owner]):
            if mask & (1 << local):
                clocks[pair] += 1
    assert clocks == ends
    for owner, events in enumerate(owners):
        for local, (pair, side) in enumerate(ROLES[owner]):
            indices = [i for i, (mask, _) in enumerate(events) if mask & (1 << local)]
            assert len(indices) == len(profiles[pair][side]) + 1
            actual = tuple(max(events[j][1] for j in range(left + 1, right + 1))
                           for left, right in zip(indices, indices[1:]))
            assert actual == tuple(profiles[pair][side]), (owner, pair, actual)
    return True


def flat_auxiliary_adapter(x, z, bc_cuts=2, flat_height=1):
    """AB/AC first profiles x/z; all other profiles constant flat_height.

    Constructs a schedule whenever max(z) <= max(x), with arbitrary positive
    profile lengths and arbitrary bc_cuts >= 2. No search is performed.
    """
    x, z = tuple(x), tuple(z)
    assert x and z and min(x + z) >= 1
    assert max(z) <= max(x) and bc_cuts >= 2 and flat_height >= 1
    a, c, h = len(x) + 1, len(z) + 1, flat_height
    maximum = max(x)
    pivot = x.index(maximum)
    profiles = ((x, (h,) * (a - 2)),
                (z, (h,) * (c - 2)),
                ((h,) * (bc_cuts - 1), (h,) * (bc_cuts - 2)))
    events = []
    # Run the AB prefix with AC and BC still unstarted.
    for i in range(pivot):
        events.append((0, 1, 0 if i == 0 else x[i - 1]))
        events.append((1, 1, 0 if i == 0 else h))
    events.append((0, 1, 0 if pivot == 0 else x[pivot - 1]))
    # B opens BC as it performs the next AB cut.
    events.append((1, 3, 0 if pivot == 0 else h))
    # The maximum X gap absorbs the complete Z copy.
    events.append((0, 2, maximum))
    events.append((2, 1, 0))
    for j in range(1, c):
        events.append((0, 3 if j == c - 1 else 2, z[j - 1]))
        if j < c - 1:
            events.append((2, 1, h))
    # AC is exhausted. Complete the entirely flat BC interaction.
    events.append((2, 2, h))
    for j in range(1, bc_cuts):
        events.append((1, 2, h))
        if j < bc_cuts - 1:
            events.append((2, 2, h))
    # C can finish. Both remaining owners can finish AB.
    for i in range(pivot + 1, a - 1):
        events.append((1, 1, h))
        events.append((0, 1, x[i]))
    return profiles, tuple(events)


def top_separator_glue(left, right, height):
    """Glue two uniform inside certificates at a common dominating height.

    Input triples are (X, Y, schedule). Output profiles are
      X = X_left ++ [height] ++ X_right
      Y = Y_left ++ [height, height] ++ Y_right.
    """
    lx, ly, lw = left
    rx, ry, rw = right
    lx, ly, rx, ry = map(tuple, (lx, ly, rx, ry))
    assert height >= 1
    assert all(g <= height for word in (lw, rw) for _, _, g in word)
    verify_profiles(((lx, ly),) * 3, height, lw)
    verify_profiles(((rx, ry),) * 3, height, rw)
    end = 2 * len(lx) + 1
    clocks = [0, 0, 0]
    events = []
    bridged_c = False
    for event in lw:
        events.append(event)
        owner, mask, _ = event
        for local, (pair, _) in enumerate(ROLES[owner]):
            if mask & (1 << local):
                clocks[pair] += 1
        if not bridged_c and clocks[1] == end and clocks[2] == end:
            events.append((2, 3, height))
            bridged_c = True
    assert clocks == [end] * 3 and bridged_c
    events.append((1, 1, height))
    seen = set()
    for owner, mask, gap in rw:
        if owner not in seen:
            gap = height
            seen.add(owner)
        events.append((owner, mask, gap))
    x = lx + (height,) + rx
    y = ly + (height, height) + ry
    return x, y, tuple(events)


def self_check():
    """Small implementation checks plus long inputs; not a proof by sampling."""
    checked = 0
    # Every 1- and 2-gap A profile over three heights, both orientations.
    profiles = [p for n in (1, 2) for p in product((1, 2, 3), repeat=n)]
    for x, z in product(profiles, repeat=2):
        if max(z) <= max(x):
            for bc in (2, 3, 7):
                p, w = flat_auxiliary_adapter(x, z, bc, 2)
                verify_profiles(p, 3, w)
                checked += 1
    rng = Random(59219)
    for _ in range(40):
        x = tuple(rng.randint(1, 3) for _ in range(rng.randint(20, 80)))
        z = tuple(rng.randint(1, max(x)) for _ in range(rng.randint(20, 80)))
        p, w = flat_auxiliary_adapter(x, z, rng.randint(2, 80), 1)
        verify_profiles(p, 3, w)
        checked += 1
    from height_schedule import solve
    seeds = [((1,), ()), ((1, 2, 3, 2, 1), (1, 1, 1, 1)),
             ((2, 1, 3), (3, 2)), ((1, 2, 1, 2, 3, 2, 1, 2, 1), (1,) * 8)]
    certificates = []
    for x, y in seeds:
        w, _ = solve(x, y, 3)
        assert w is not None
        certificates.append((x, y, w))
    glued = 0
    for left, right in product(certificates, repeat=2):
        x, y, w = top_separator_glue(left, right, 3)
        verify_profiles(((x, y),) * 3, 3, w)
        glued += 1
    return {'flat_adapter_certificates_verified': checked,
            'top_separator_certificates_verified': glued,
            'target_schedule_search_used': False,
            'scope': 'Constructor checks; general proofs are in GLUING.md'}


if __name__ == '__main__':
    import json
    print(json.dumps(self_check()))
