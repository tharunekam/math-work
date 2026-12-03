"""Exact scalar checks for point/lane indexing, window thresholds, boundaries, expansion and folds."""
import hashlib
import json
from pathlib import Path
import random
from packed import N, blue_window, broadcast, expand15, fold_lanes, pack, unpack

HERE = Path(__file__).resolve().parent
rng = random.Random(242879118)
counts = {"point_lane_fields":0, "valid_window_lanes":0,"expanded_point_lanes":0}
for width in (1,3,8,17):
    limit=(1<<width)-1
    full=(1<<(N*width))-1
    for kind in ("random","sparse_holes","boundary","all"):
        if kind=="random":
            blue=[rng.getrandbits(width) for _ in range(N)]
        elif kind=="sparse_holes":
            blue=[limit ^ (rng.getrandbits(width) & rng.getrandbits(width) & rng.getrandbits(width)) for _ in range(N)]
        elif kind=="boundary":
            blue=[limit if q not in (0,1,14,15,107,108,201,202,203,216,217) else rng.getrandbits(width) for q in range(N)]
        else:
            blue=[limit]*N
        matrix=pack(blue,width)
        assert unpack(matrix,width)==blue
        assert fold_lanes(matrix,width)==__import__('functools').reduce(int.__or__,blue,0)
        broadcast_test=rng.getrandbits(width)
        assert unpack(broadcast(broadcast_test,width),width)==[broadcast_test]*N
        counts["point_lane_fields"]+=N*width
        for d in range(1,16):
            whole, almost=blue_window(matrix,full,width*d)
            anchor_limit=N-14*d
            expected=[0]*N
            for a in range(anchor_limit):
                for j in range(width):
                    n=sum((blue[a+t*d]>>j)&1 for t in range(15))
                    assert (whole>>(a*width+j)&1)==(n==15)
                    assert (almost>>(a*width+j)&1)==(n>=14)
                    if n>=14:
                        for t in range(15): expected[a+t*d]|=1<<j
                    counts["valid_window_lanes"]+=1
            valid=(1<<(anchor_limit*width))-1
            assert unpack(expand15(almost & valid,width*d),width)==expected
            counts["expanded_point_lanes"]+=N*width
report={"random_seed":242879118,"widths":[1,3,8,17],"point_count":N,"cases":["random","sparse_holes","boundary","all"],"counts":counts,"status":"passed","script_sha256":hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),"packed_sha256":hashlib.sha256((HERE/"packed.py").read_bytes()).hexdigest()}
(HERE/"primitive-checks.json").write_text(json.dumps(report,indent=2)+"\n")
print(report)
