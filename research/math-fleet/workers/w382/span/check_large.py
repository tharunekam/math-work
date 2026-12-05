"""Replay a dense-fringe TSV certificate against an independently enumerated catalogue."""
import argparse
from collections import Counter
import gzip
import hashlib
import io
import json
from pathlib import Path
from dense_fringes import dense
from check_covers import members_for_positions

def verified_input(path):
    if path.is_file():
        return path.read_bytes()
    manifest = json.loads((path/"manifest.json").read_bytes())
    data = bytearray()
    for item in manifest["parts"]:
        name = item["file"]
        assert Path(name).name == name and name.startswith("part-")
        raw = (path/name).read_bytes()
        assert len(raw) == item["bytes"] and hashlib.sha256(raw).hexdigest() == item["sha256"]
        data.extend(raw)
    assert len(data) == manifest["compressed_bytes"]
    assert hashlib.sha256(data).hexdigest() == manifest["compressed_sha256"]
    return data

def verify(width, file):
    raw = verified_input(file)
    profiles, nodes = dense(width)
    n = len(profiles)
    inverted = [bytearray((n+7)//8) for _ in range(width)]
    for j, mask in enumerate(profiles):
        while mask:
            b = mask & -mask
            inverted[b.bit_length()-1][j//8] |= 1 << (j%8)
            mask ^= b
    columns = [int.from_bytes(b, "little") for b in inverted]
    del inverted
    universe = (1<<n)-1
    right_cache = {}
    covered = 0
    count = 0
    physical = 0
    source = hashlib.sha256()
    with gzip.GzipFile(fileobj=io.BytesIO(raw), mode="rb") as stream:
        for line in stream:
            source.update(line)
            anchor, *codes = map(int, line.split())
            assert 0 < anchor < 1<<width and codes
            sites = [j for j in range(width) if anchor>>j&1]
            local = 0
            for code in codes:
                step, start = divmod(code,128)
                points = [start+j*step for j in range(4)]
                assert step>0 and points[-1]<45+width
                left = [x for x in points if x<width]
                right = tuple(x-45 for x in points if x>=45)
                assert left and right and len(left)+len(right)==4
                assert all(anchor>>x&1 for x in left)
                if right not in right_cache:
                    right_cache[right] = members_for_positions(right,columns,universe)
                local |= right_cache[right]
            assert local==universe
            covered |= members_for_positions(sites,columns,universe)
            count += 1
            physical += len(codes)
    assert covered==universe
    return dict(width=width,span=45+width,threshold=19,nodes=nodes,profiles=n,
                by_population=dict(sorted(Counter(x.bit_count() for x in profiles).items())),
                incompatible_pairs=n*n,anchors=count,physical_witnesses=physical,
                distinct_right_masks=len(right_cache),tsv_sha256=source.hexdigest(),
                compressed_sha256=hashlib.sha256(raw).hexdigest())

if __name__=="__main__":
    args=argparse.ArgumentParser()
    args.add_argument("width",type=int)
    args.add_argument("certificate",type=Path)
    cfg=args.parse_args()
    print(json.dumps(verify(cfg.width,cfg.certificate),indent=2))
