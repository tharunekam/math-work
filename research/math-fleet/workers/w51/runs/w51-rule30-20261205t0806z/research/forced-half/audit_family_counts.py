"""Independent exhaustive arithmetic-progression counts for finite driver lists."""
import json


def survives(p, z, n, e, h):
    for t in range(e + h):
        b = (z >> (t % p)) & 1
        next_b = (z >> ((t + 1) % p)) & 1
        if t >= e and b and n % 2 == next_b:
            return False
        n = (n >> 1) ^ (n | (2 * n + b))
    return True


def replay():
    records = []
    seed_count = driver_count = union_count = common_count = 0
    for length in range(1, 4):
        ds = [(p, z) for p in range(1, length + 1) for z in range(1, 1 << p)]
        needed = len(ds).bit_length()
        for k in (needed - 1, needed):
            for a, e, m in ((0, 0, 1), (17, 1, 3), (417, 2, 5), (1209, 4, 7)):
                h = length * k
                width = 1 << h
                counts = [0] * len(ds)
                union = 0
                first = None
                for i in range(width):
                    n = a + ((m * i) << e)
                    flags = [survives(p, z, n, e, h) for p, z in ds]
                    counts = [c + int(b) for c, b in zip(counts, flags)]
                    if any(flags):
                        union += 1
                    elif first is None:
                        first = i
                exact = [1 << sum(not ((z >> (t % p)) & 1) for t in range(e, e + h))
                         for p, z in ds]
                assert counts == exact and union <= sum(exact)
                assert (union << k) <= len(ds) * width
                if len(ds) < 1 << k:
                    assert first is not None
                seed_count += width
                driver_count += width * len(ds)
                union_count += union
                common_count += first is not None
                records.append(dict(L=length, k=k, a=a, e=e, m=m, drivers=len(ds),
                                    width=width, any_avoid=union, weighted_budget=sum(exact),
                                    first_common_index=first))
    return dict(seed_blocks=len(records), individual_seeds=seed_count,
                driver_seed_windows=driver_count, union_memberships=union_count,
                blocks_with_common_seed=common_count, records=records)


if __name__ == "__main__":
    print(json.dumps(replay(), indent=2))
