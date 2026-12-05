"""Verify every rectangle certificate directly on the two physical integer intervals."""
import json
from pathlib import Path
from dense_fringes import dense

def members_for_positions(positions, inverted, universe):
    members = universe
    for position in positions:
        members &= inverted[position]
    return members

def check(width, case):
    profiles, nodes = dense(width)
    assert len(profiles) == case["population"] and len(profiles)**2 == case["ordered_pairs"]
    vectors = [bytearray((len(profiles)+7)//8) for _ in range(width)]
    for index, mask in enumerate(profiles):
        while mask:
            bit = mask & -mask
            vectors[bit.bit_length()-1][index//8] |= 1 << (index % 8)
            mask ^= bit
    indexed = [int.from_bytes(v, "little") for v in vectors]
    universe = (1 << len(profiles)) - 1
    all_left = 0
    witnesses = 0
    for anchor, codes in case["anchors"]:
        assert 0 < anchor < (1 << width)
        anchor_positions = [i for i in range(width) if anchor >> i & 1]
        all_left |= members_for_positions(anchor_positions, indexed, universe)
        all_right = 0
        for code in codes:
            d, a = divmod(code, 128)
            points = [a + j*d for j in range(4)]
            assert d > 0 and points[-1] < 45 + width
            left = [x for x in points if x < width]
            right = [x-45 for x in points if x >= 45]
            assert left and right and len(left) + len(right) == 4
            assert all(anchor >> x & 1 for x in left)
            all_right |= members_for_positions(right, indexed, universe)
        assert all_right == universe
        witnesses += len(codes)
    assert all_left == universe
    return {"width": width, "span": width+45, "visited": nodes, "profiles": len(profiles),
            "all_pairs": len(profiles)**2, "anchors": len(case["anchors"]), "witnesses": witnesses}

if __name__ == "__main__":
    import gzip
    primary = Path(__file__).with_name("crossing-covers.json")
    extra = primary.with_name("crossing-covers-38.json.gz")
    documents = [json.loads(primary.read_text()), json.loads(gzip.decompress(extra.read_bytes()))]
    result = []
    for data in documents:
        assert data["fringe_start"] == 45 and data["threshold"] == 19
        result.extend(check(int(d), c) for d, c in data["cases"].items())
    assert [r["width"] for r in result] == list(range(33, 39))
    print(json.dumps(result, indent=2))
