"""Encode the surviving oriented bottom rows as differences of exact root ordinals."""
import argparse
import hashlib
import json
from pathlib import Path


def encode_rows(inventory, source, dest):
    labels = inventory["labels"]
    side = inventory["side"]
    # A tile strictly smaller in both orientations lies in the interior.
    smallest = min(labels)
    interior = smallest if len(labels) > 1 and smallest + 1 < sorted(labels)[1] else None
    anchor = max(labels)
    anchor_width = inventory.get("anchor_width", anchor)
    if anchor_width not in (anchor, anchor + 1):
        raise ValueError("invalid orientation of the anchor")
    def widths(k):
        if k == interior:
            return ()
        return (anchor_width,) if k == anchor else (k, k + 1)
    n = len(labels)
    suffix = [[0] * (side + 1) for _ in range(n + 1)]
    suffix[n][0] = 1
    for i in range(n - 1, -1, -1):
        k = labels[i]
        for width in range(side + 1):
            suffix[i][width] = suffix[i + 1][width]
            for option in widths(k):
                if option <= width:
                    suffix[i][width] += suffix[i + 1][width - option]
    def rank(used, flipped):
        position, remaining, answer = 0, side, 0
        if not used or flipped & ~used:
            raise ValueError("invalid boundary bit masks")
        while used:
            wanted = (used & -used).bit_length() - 1
            for i in range(position, wanted + 1):
                k = labels[i]
                if k == interior:
                    if i == wanted:
                        raise ValueError("interior rectangle is on a boundary")
                    continue
                turned = bool(flipped & (1 << i))
                actual = anchor_width if k == anchor else k + int(turned)
                for width in widths(k):
                    if width > remaining:
                        continue
                    if i == wanted and width == actual:
                        break
                    answer += suffix[i + 1][remaining - width]
                if i == wanted:
                    if actual > remaining or (k == anchor and turned):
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
