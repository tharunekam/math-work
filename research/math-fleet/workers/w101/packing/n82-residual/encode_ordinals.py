"""Encode the surviving oriented bottom rows as differences of exact root ordinals."""
import argparse
import hashlib
import json
from pathlib import Path


def encode_rows(inventory, source, dest):
    labels = inventory["labels"]
    side = inventory["side"]
    # The 4-by-5 tile is ruled out by the independently checked interior theorem.
    smallest = min(labels)
    assert max(smallest, smallest + 1) < sorted(labels)[1]
    anchor = max(labels)
    n = len(labels)
    suffix = [[0] * (side + 1) for _ in range(n + 1)]
    suffix[n][0] = 1
    for i in range(n - 1, -1, -1):
        k = labels[i]
        for width in range(side + 1):
            suffix[i][width] = suffix[i + 1][width]
            if k == smallest:
                continue
            if k <= width:
                suffix[i][width] += suffix[i + 1][width - k]
            if k != anchor and k + 1 <= width:
                suffix[i][width] += suffix[i + 1][width - k - 1]
    def rank(used, flipped):
        position, remaining, answer = 0, side, 0
        if not used or flipped & ~used:
            raise ValueError("invalid boundary bit masks")
        while used:
            wanted = (used & -used).bit_length() - 1
            for i in range(position, wanted + 1):
                k = labels[i]
                if k == smallest:
                    if i == wanted:
                        raise ValueError("interior rectangle is on a boundary")
                    continue
                actual = k + int(bool(flipped & (1 << i)))
                for width in range(k, k + (1 if k == anchor else 2)):
                    if width > remaining:
                        continue
                    if i == wanted and width == actual:
                        break
                    answer += suffix[i + 1][remaining - width]
                if i == wanted:
                    if actual > remaining or (k == anchor and actual != k):
                        raise ValueError("impossible orientation")
                    remaining -= actual
            position = wanted + 1
            used &= used - 1
        if remaining:
            raise ValueError("boundary does not span the square")
        return answer
    result = bytearray()
    previous, count = -1, 0
    trailer = None
    with source.open() as f:
        for line in f:
            t = line.strip().split()
            if t[0] != "retain":
                trailer = line.strip()
                continue
            ordinal = rank(int(t[1], 16), int(t[2], 16))
            if ordinal <= previous or ordinal >= suffix[0][side]:
                raise ValueError("rows must be increasing valid root ordinals")
            diff = ordinal - previous
            while diff >= 128:
                result.append((diff & 127) | 128)
                diff >>= 7
            result.append(diff)
            previous, count = ordinal, count+1
    dest.write_bytes(result)
    return {"total_allowed":suffix[0][side],"retained":count,"last_ordinal":previous,
            "binary_bytes":len(result),"binary_sha256":hashlib.sha256(result).hexdigest(),
            "screen_trailer":trailer,"encoding":"Unsigned base-128 little-endian varints of successive positive differences, with previous ordinal initially -1."}


if __name__ == "__main__":
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("inventory",type=Path)
    ap.add_argument("screen",type=Path)
    ap.add_argument("out",type=Path)
    a=ap.parse_args()
    print(json.dumps(encode_rows(json.loads(a.inventory.read_text()),a.screen,a.out)))
