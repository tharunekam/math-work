"""Numerical replay of the autonomous white-wall progression formulation."""
import json
from check_forced_half import packed_tick, coordinate_tick


def replay(K=12, P=32, A=31, horizon=1000):
    records = 0
    longest = latest = -1
    longest_case = latest_case = None
    maxima = [-1] * (P + 1)
    for init in range(1 << K):
        state, bits = init, []
        for t in range(horizon + 1):
            bits.append(state & 1)
            state = packed_tick(state, 0)
        for a in range(A + 1):
            for p in range(2, P + 1):
                found = next((k for k, bit in enumerate(bits[a::p]) if not bit), None)
                assert found is not None
                records += 1
                maxima[p] = max(maxima[p], found)
                if found > longest:
                    longest = found
                    longest_case = dict(init=init, a=a, p=p, k=found)
                if a + found*p > latest:
                    latest = a + found*p
                    latest_case = dict(init=init, a=a, p=p, k=found)
    for item in [longest_case, latest_case]:
        row = [(item["init"] >> j) & 1 for j in range(K)]
        a, p, k = item["a"], item["p"], item["k"]
        for t in range(a + k*p + 1):
            if t >= a and (t-a) % p == 0:
                assert bool(row[0]) == (t < a+k*p)
            row = coordinate_tick(row, 0)
    return dict(support_below=K, last_start=A, largest_stride=P, numerical_horizon=horizon,
                checked_progressions=records, longest_black_prefix=longest, longest_example=longest_case,
                latest_first_white_time=latest, latest_example=latest_case, maxima_by_stride=maxima[2:])


if __name__ == "__main__":
    print(json.dumps(replay(), indent=2))
