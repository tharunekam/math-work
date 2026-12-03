"""Compare all lanes at k=7,10,13 using two independent models, plus scalar samples."""
import datetime
import hashlib
import json
import platform
import random
import time
from pathlib import Path
from packed import N, assignment_planes, order_choices, pack, propagate, row_reference, scalar_reference, unpack

HERE = Path(__file__).resolve().parent


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main():
    states = json.loads((HERE / "states.json").read_text())
    results = []
    for item in states["records"]:
        r = set(item["red"])
        v = set(item["possible"])
        for k in (7, 10, 13):
            points = order_choices(r, v, item["planner"]["plan_by_split_index"], k)
            width, reds, blues = assignment_planes(r, v, points)
            start = time.perf_counter()
            alive, red, blue, rounds = propagate(width, pack(reds, width), pack(blues, width))
            packed_seconds = time.perf_counter() - start
            start = time.perf_counter()
            alive2, red2, blue2, ref_rounds = row_reference(width, reds, blues)
            ref_seconds = time.perf_counter() - start
            assert alive == alive2 and unpack(red, width) == red2 and unpack(blue, width) == blue2
            test_lanes = {0, width-1}
            live = [j for j in range(width) if alive >> j & 1]
            test_lanes.update(live[:2])
            test_lanes.update(random.Random(1000*item["leaf"]+k).sample(range(width), 4))
            for j in sorted(test_lanes):
                rr={q for q in range(N) if reds[q] >> j & 1}
                bb={q for q in range(N) if blues[q] >> j & 1}
                scalar = scalar_reference(rr, bb)
                assert (scalar is not None) == bool(alive >> j & 1)
                if scalar is not None:
                    assert scalar == ({q for q in range(N) if red2[q]>>j&1}, {q for q in range(N) if blue2[q]>>j&1})
            result = {"leaf":item["leaf"],"k":k,"points":points,"lanes":width,"survive":len(live),"closed":width-len(live),"rounds":rounds,"packed_seconds":round(packed_seconds,6),"independent_point_model_seconds":round(ref_seconds,6),"independent_point_model_rounds":ref_rounds,"all_lane_terminal_states_match":True,"scalar_checked_lanes":sorted(test_lanes),"survivors_mask_hex":hex(alive)}
            results.append(result)
            print({key:result[key] for key in ("leaf","k","closed","survive","rounds","packed_seconds")},flush=True)
    info={"scope":"Native propagation only. A surviving lane is an unresolved partial coloring.","python":platform.python_version(),"completed_at":datetime.datetime.now(datetime.timezone.utc).isoformat(),"hashes":{f:digest(HERE/f) for f in ["states.json","packed.py","run.py","build_inputs.py"]},"results":results}
    (HERE/"fixed-results.json").write_text(json.dumps(info, indent=2)+"\n")


if __name__=="__main__":
    main()
