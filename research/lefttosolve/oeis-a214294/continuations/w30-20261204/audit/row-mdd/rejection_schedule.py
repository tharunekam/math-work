"""Replay one independently specified rejection height per candidate."""
import base64
import hashlib
import json
from pathlib import Path
import sys
import time
import zlib

from certify_caps import packet, solve, windows
from row_mdd import Relation
from verify_row_mdd import verify


def main():
    archive_path, old, lift, out = map(Path, sys.argv[1:])
    archive = json.loads(archive_path.read_bytes())
    sequences = windows([old, lift])
    planned = [zlib.decompress(base64.b64decode(archive[k + '_first_rejected']))
               for k in ('four', 'five')]
    d = Relation(1)
    survivors = []
    started = time.monotonic()
    for h in range(1, 17):
        d.h = h
        d.zero = 1
        for level in range(1, h + 3):
            d.zero = d.mk(level, (d.zero, 0, 0, 0))
        d.frontier_ids.add(d.zero)
        for family, (sequence, plan) in enumerate(zip(sequences, planned)):
            assert len(plan) == len(sequence) and all(1 <= x <= 17 for x in plan)
            assigned = [i for i, depth in enumerate(plan) if min(depth, 16) == h]
            failed = {}
            live = solve(d, sequence, assigned, failed, h)
            assert all(plan[i] == h for i in failed)
            assert all(plan[i] == 17 for i in live)
            survivors.extend((family, i) for i in live)
    nodes, steps = packet(d)
    generated_seconds = time.monotonic() - started
    verified = verify(nodes, steps, archive, *sequences)
    result = dict(coverage=[len(s) for s in sequences], survivors=survivors,
                  node_bytes=len(nodes), step_bytes=len(steps), combined_bytes=len(nodes)+len(steps),
                  compressed_bytes=len(zlib.compress(nodes + steps, 9)),
                  node_sha256=hashlib.sha256(nodes).hexdigest(), step_sha256=hashlib.sha256(steps).hexdigest(),
                  generation_seconds=generated_seconds, check_seconds=time.monotonic()-started-generated_seconds,
                  inclusion=verified, **d.stats())
    (out/'rejection-only.json').write_text(json.dumps(result, indent=2)+'\n')
    print(json.dumps(result))

if __name__ == '__main__':
    main()
