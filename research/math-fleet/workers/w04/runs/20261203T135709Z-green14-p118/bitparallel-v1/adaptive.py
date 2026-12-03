"""Close each residual by covering both colors of every live, unassigned split point."""
import argparse
import collections
import datetime
import hashlib
import json
from pathlib import Path
import platform
import time
from packed import N, RUNS, pack, propagate, row_reference, unpack

HERE = Path(__file__).resolve().parent
BOARD = (1 << N) - 1
ROW_MASKS = [sum(1 << p for p in row) for row in RUNS]


def branch_point(red, blue, index, plan):
    unknown = BOARD ^ (red | blue)
    if index < len(plan) and (unknown >> plan[index]) & 1:
        return plan[index]
    best = 16
    bits = 0
    for row in ROW_MASKS:
        if red & row:
            continue
        left = unknown & row
        size = left.bit_count()
        if size < best:
            best, bits = size, left
        if best == 2:
            break
    if not 2 <= best <= 15:
        raise RuntimeError("A live lane lacks a legitimate unresolved progression")
    return bits.bit_length() - 1


def transpose(states):
    reds, blues = [0]*N, [0]*N
    for j, (r, b, _) in enumerate(states):
        flag = 1 << j
        for value, colors in ((r, reds), (b, blues)):
            while value:
                point_bit = value & -value
                value ^= point_bit
                colors[point_bit.bit_length()-1] |= flag
    return reds, blues


def extract(planes, flag):
    return sum(1<<p for p, plane in enumerate(planes) if plane & flag)


def verify(item, block, reference):
    initial_r = sum(1<<p for p in item["red"])
    initial_b = BOARD ^ sum(1<<p for p in item["possible"])
    queue = [(initial_r, initial_b, 0)]
    plan = item["planner"]["plan_by_split_index"]
    depth = 0
    levels = []
    cover = hashlib.sha256()
    packed_time = 0.0
    ref_time = 0.0
    total_splits = total_closed = total_batches = total_rounds = 0
    start = time.perf_counter()
    while queue:
        next_queue = []
        closed = splits = batches = rounds = 0
        for off in range(0, len(queue), block):
            states = queue[off:off+block]
            width = len(states)
            source_r, source_b = transpose(states)
            stamp = time.perf_counter()
            live, red_packed, blue_packed, sweeps = propagate(width, pack(source_r,width), pack(source_b,width))
            packed_time += time.perf_counter() - stamp
            reds, blues = unpack(red_packed,width), unpack(blue_packed,width)
            if reference:
                stamp = time.perf_counter()
                live2, r2, b2, _ = row_reference(width, source_r, source_b)
                ref_time += time.perf_counter() - stamp
                assert (live, reds, blues) == (live2, r2, b2)
            for j, (old_r, old_b, idx) in enumerate(states):
                flag = 1 << j
                if not live & flag:
                    closed += 1
                    cover.update(b"x")
                    continue
                r, b = extract(reds,flag), extract(blues,flag)
                assert not r & b and (r & old_r) == old_r and (b & old_b) == old_b
                p = branch_point(r,b,idx,plan)
                assert not (r|b) >> p & 1
                cover.update(bytes((ord("s"), p)))
                next_queue.append((r | (1<<p), b, 2*idx+1))
                next_queue.append((r, b | (1<<p), 2*idx+2))
                splits += 1
            batches += 1
            rounds += sweeps
        assert len(queue) == closed+splits and len(next_queue) == 2*splits
        levels.append({"depth":depth,"input":len(queue),"closed":closed,"split":splits,"output":len(next_queue),"packed_batches":batches,"sweeps":rounds})
        total_closed += closed
        total_splits += splits
        total_batches += batches
        total_rounds += rounds
        queue = next_queue
        depth += 1
        assert depth <= N+1
    assert total_closed == total_splits+1
    return {"leaf":item["leaf"], "block_width_limit":block, "all_leaf_lanes_closed":True,
            "every_live_lane_split_both_colors":True, "every_batch_compared_to_independent_row_model":reference,
            "total_lanes":total_closed+total_splits,"contradictory_lanes":total_closed,
            "split_lanes":total_splits,"batches":total_batches,"sweeps":total_rounds,
            "deepest_split_level_or_terminal":depth-1,"peak_level_width":max(level["input"] for level in levels),
            "packed_propagation_seconds":round(packed_time,6), "reference_propagation_seconds":round(ref_time,6),
            "wall_seconds":round(time.perf_counter()-start,6), "coverage_transcript_sha256":cover.hexdigest(),
            "levels":levels}


def main():
    parser=argparse.ArgumentParser()
    parser.add_argument("--leaf",type=int,choices=[1152,1343],required=True)
    parser.add_argument("--block",type=int,default=128)
    parser.add_argument("--reference",action="store_true")
    args=parser.parse_args()
    assert 1 <= args.block <= 4096
    states=json.loads((HERE/"states.json").read_text())
    item=next(r for r in states["records"] if r["leaf"]==args.leaf)
    outcome=verify(item,args.block,args.reference)
    result={"scope":"Native coverage of a single anchored p=118 residual, no Lean result.",
            "python":platform.python_version(),"checked_at":datetime.datetime.now(datetime.timezone.utc).isoformat(),
            "hashes":{p:hashlib.sha256((HERE/p).read_bytes()).hexdigest() for p in ("states.json","adaptive.py","packed.py")},
            "result":outcome}
    tag="-double" if args.reference else ""
    (HERE/f"adaptive-{args.leaf}-b{args.block}{tag}.json").write_text(json.dumps(result,indent=2)+"\n")
    print({k:v for k,v in outcome.items() if k!="levels"},flush=True)


if __name__=="__main__":
    main()
