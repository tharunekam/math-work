"""Check the frozen 36-support native catalogue and both signed mask archives.

Usage: python verify-complete-native-pencils.py /path/to/global-cap
The checkout must include the original global-vector-hosts coset result and
the native-36-complete archives in addition to the per-support receipts.
"""
import base64
import hashlib
import json
from pathlib import Path
import runpy
import sys
import zlib


N = 2187
MASK_LENGTH = (N * N + 7) // 8
ORDER = [27,29,24,21,0,5,7,30,18,4,1,33,28,20,13,2,16,3,17,
         6,22,8,23,9,25,10,26,11,31,12,32,14,34,15,35]


def sha(data):
    return hashlib.sha256(data).hexdigest()


def read(path):
    return json.loads(path.read_bytes())


def mask(archive):
    data = zlib.decompress(base64.b64decode(archive["bitmask_zlib_base64"], validate=True))
    if len(data) != MASK_LENGTH or sha(data) != archive["bitmask_sha256"]:
        raise ValueError("signed-cell archive length or digest")
    return int.from_bytes(data, "little")


def raw(value):
    return value.to_bytes(MASK_LENGTH, "little")


def require(condition, message):
    if not condition:
        raise ValueError(message)


def verify(root):
    data = read(root / "native-short-equivalences-and-1996.json")
    neg = read(root / "native-36-complete-absolute-signed.json")
    pos = read(root / "native-36-complete-possible-signed.json")
    old = read(root / "native-exclusive-345.json")
    require((old["original_support"], old["total_bare_rejections"],
             old["support_19_remaining"]) == (19, 198, 515), "support 19 anchor")
    excluded = {i:set() for i in range(36)}
    for r in data["exclusions_from_cap"]:
        excluded[r["i"]].add(r["id"])
    for i, key in data["additional_three_plane_rows"]:
        excluded[i].add(key)
    absolute = mask(read(root / "absolute-signed-626663.json"))
    baseline = absolute
    count = 70724
    for index, support in enumerate(ORDER):
        row = read(root / f"native-support{support}-pencil-complete.json")
        ids = row["excluded_signed_row_ids"]
        require(row["original_support"] == support and len(set(ids)) == len(ids),
                f"support {support} signed coverage")
        require(not excluded[support].intersection(ids), f"repeated row on {support}")
        excluded[support].update(ids)
        require(count == row["before_native_rows"], f"domain before {support}")
        count -= len(ids)
        require(count == row["remaining_native_rows"], f"domain after {support}")
        delta = mask(row)
        require(delta.bit_count() == row["global_cell_delta"], f"{support} delta")
        if index >= 10:
            require(not (absolute & delta), f"previously excluded signed cell at {support}")
            absolute |= delta
            require(sha(raw(absolute)) == row["absolute_signed_sha256"], f"hash after {support}")

    geom = runpy.run_path(str(root / "verify-native-equivalences.py"))
    occupied, supports = geom["initial"](data["coordinate_catalogue"])
    counts = [0] * 36
    possible = bytearray(MASK_LENGTH)
    for support, space in enumerate(supports):
        prior = data["previous_rows_by_support"][support]
        prior_mask = base64.b64decode(prior["survivor_bitmap"], validate=True)
        total = 0
        for key, (shorts, cells) in enumerate(geom["placements"](*space, occupied), 1):
            total += 1
            bit = key - 1
            if not prior_mask[bit // 8] & (1 << (bit % 8)) or key in excluded[support]:
                continue
            require(len(shorts) == 4 and len(cells) == 13, f"invalid signed host {support}/{key}")
            counts[support] += 1
            for axis, signed_sum in cells:
                index = N * axis + signed_sum
                possible[index // 8] |= 1 << (index % 8)
        require(total == prior["domain"], f"physical initial catalogue size on {support}")

    require(sum(counts) == count == pos["remaining_native_rows"] == neg["all_current_native_rows"],
            "complete native row count")
    require(counts == pos["per_support"] == neg["per_support_surviving_signed_rows"],
            "per-support viable counts")
    require(possible == raw(mask(pos)), "reconstructed native positive OR")
    require(mask(neg) == absolute, "reconstructed native-lineage signed mask")
    coset = mask(read(root.parents[2] / "global-vector-hosts" / "incidence-hosts-forbidden-sums.json"))
    require(not ((absolute ^ baseline) & coset), "coset overlaps a newly removed native cell")
    require((absolute & coset).bit_count() == 96, "historical coset overlap")
    both = absolute | coset
    require(both.bit_count() == neg["combined_absolute_count"] and
            sha(raw(both)) == neg["combined_absolute_sha256"], "combined native and coset archive")
    print(json.dumps({"initial_signed_rows":sum(x["domain"] for x in data["previous_rows_by_support"]),
                      "live_native_rows":count, "possible_native_cells":int.from_bytes(possible,"little").bit_count(),
                      "native_absolute_cells":absolute.bit_count(), "combined_absolute_cells":both.bit_count(),
                      "native_possible_sha256":sha(possible), "native_absolute_sha256":sha(raw(absolute)),
                      "combined_sha256":sha(raw(both))}, sort_keys=True))


if __name__ == "__main__":
    verify(Path(sys.argv[1]).resolve())
