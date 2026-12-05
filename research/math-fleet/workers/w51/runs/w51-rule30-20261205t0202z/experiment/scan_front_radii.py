"""Finite singleton-orbit check of the strict first-discrepancy criterion."""

import hashlib
import json


MAX_ONSET = 1024
MAX_LAG = 128
BOUND = MAX_ONSET + MAX_LAG
# A witness at (T,U) gives a center difference by T+w and U+w, w <= U.
# Keeping 2*BOUND ticks therefore accommodates every finite check below.
ORIGIN = 2 * BOUND + 1
SEED = 1 << ORIGIN


def rows():
    result = [SEED]
    for _ in range(2 * BOUND):
        row = result[-1]
        result.append((row << 1) ^ (row | (row >> 1)))
    return result


def check_orientation(history):
    # Independent sitewise recurrence validates the coordinate convention.
    cells = {0}
    for t in range(97):
        packed = sum(1 << (ORIGIN + i) for i in cells)
        assert packed == history[t]
        cells = {
            i for i in range(-t-1, t+2)
            if ((i-1 in cells) != ((i in cells) or (i+1 in cells)))
        }


def run():
    history = rows()
    check_orientation(history)
    center = [bool(row & SEED) for row in history]
    digest = hashlib.sha256()
    by_lag = []
    for p in range(1, MAX_LAG + 1):
        hits = []
        same_center = 0
        max_delay = 0
        for t in range(MAX_ONSET + 1):
            u = t + p
            delta = history[t] ^ history[u]
            western = delta & (SEED - 1)
            eastern = delta >> (ORIGIN + 1)
            assert western and eastern
            w = ORIGIN - (western.bit_length() - 1)
            e = (eastern & -eastern).bit_length()
            assert 1 <= min(e, w) <= max(e, w) <= u
            if center[t] != center[u]:
                continue
            same_center += 1
            if not w < e:
                continue
            k = next(k for k in range(1, w + 1) if center[t+k] != center[u+k])
            assert k == w
            hits.append(t)
            max_delay = max(max_delay, k)
            digest.update(f"{p},{t},{e},{w},{k}\n".encode("ascii"))
        gaps = [(b-a, a, b) for a, b in zip(hits, hits[1:])]
        by_lag.append({
            "lag": p, "same_center_count": same_center, "strict_witness_count": len(hits),
            "first": hits[0], "last": hits[-1], "largest_internal_gap_and_endpoints": max(gaps),
            "largest_center_split_delay": max_delay,
        })
    return {
        "max_onset": MAX_ONSET, "max_lag": MAX_LAG, "pairs_tested": (MAX_ONSET + 1) * MAX_LAG,
        "direct_sitewise_rows_checked": 97, "record_order": "lag,onset,east_radius,west_radius,first_center_split",
        "record_sha256": digest.hexdigest(), "same_center_pairs": sum(row["same_center_count"] for row in by_lag),
        "strict_witness_count": sum(row["strict_witness_count"] for row in by_lag),
        "by_lag": by_lag,
    }


if __name__ == "__main__":
    print(json.dumps(run(), sort_keys=True, indent=2))
