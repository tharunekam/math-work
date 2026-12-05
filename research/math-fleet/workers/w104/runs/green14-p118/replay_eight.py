"""Replay W04's archived branch covers from raw pins, packing all terminal cubes together."""
import base64
from collections import deque
import hashlib
import json
import lzma
from pathlib import Path
import sys
from time import perf_counter

here = Path(__file__).resolve().parent
original = here / "upstream"
sys.path.insert(0, str(original))
from packed import N, pack, propagate, row_reference

records = json.loads((original / "compact-traces.json").read_text())["leaves"]
def digest(data):
    return hashlib.sha256(data).hexdigest()

def verify(leaf):
    item = json.loads((original / f"state-{leaf}.json").read_text())
    pins = [(118, True), (217, True)] + [(p, False) for p in range(108, 118)]
    pins += [(p, a == "choose") for _, _, a, p in item["path"]]
    rb = [sum(1 << p for p, v in pins if v == c) for c in (True, False)]
    assert rb[0] & rb[1] == 0
    rec = records[str(leaf)]
    hints = lzma.decompress(base64.b64decode(rec["hints_xz_base64"]))
    topo = base64.b64decode(rec["topology_base64"])
    q = deque([rb])
    width = len(hints) + 1
    stride = (width + 7) // 8
    packed = [[bytearray(stride) for _ in range(N)] for _ in range(2)]
    n = h = finished = 0
    while q:
        r, b = q.popleft()
        is_split = (topo[n // 8] >> (n % 8)) & 1
        n += 1
        if is_split:
            point = hints[h]
            h += 1
            assert point < 218 and not (r | b) & (1 << point)
            q.extend([(r | (1 << point), b), (r, b | (1 << point))])
        else:
            byte, bit = divmod(finished, 8)
            for rows, mask in zip(packed, (r, b)):
                while mask:
                    one = mask & -mask
                    rows[one.bit_length()-1][byte] |= 1 << bit
                    mask ^= one
            finished += 1
    assert h == len(hints) and finished == width and n == 2*width-1
    assert (n+7)//8 == len(topo) and int.from_bytes(topo,"little") >> n == 0
    arrays = [[int.from_bytes(row, "little") for row in rows] for rows in packed]
    integers = [pack(rows, width) for rows in arrays]
    start = perf_counter()
    result = propagate(width, *integers)
    elapsed_packed = perf_counter() - start
    start = perf_counter()
    separate = row_reference(width, *arrays)
    elapsed_arrays = perf_counter() - start
    assert result[0] == separate[0] == 0 and result[3] == separate[3]
    return {"archived_residual": leaf, "cover_nodes": n, "root_and_decision_pins": len(pins),
            "terminal_cubes": width, "sweeps_from_raw_pins": result[3], "final_live": result[0],
            "packed_seconds":round(elapsed_packed,3), "row_array_seconds":round(elapsed_arrays,3),
            "packed_input_sha256":[digest(x.to_bytes((N*width+7)//8, "little")) for x in integers],
            "archived_hints_sha256":digest(hints), "archived_topology_sha256":digest(topo)}
if __name__ == "__main__":
    rows = []
    for leaf in json.loads((original/"selection.json").read_text())["leaves"]:
        row = verify(leaf)
        print(leaf, row["terminal_cubes"], row["sweeps_from_raw_pins"], flush=True)
        rows.append(row)
    receipt = {"scope":"Eight archived residuals, two native propagation implementations",
               "archive_commit":"8f5b6503f8af31609951af0518e069a684882a9a",
               "results":rows, "total_terminal_cubes": sum(r["terminal_cubes"] for r in rows)}
    (here/"eight-residuals-native.json").write_text(json.dumps(receipt, indent=2)+"\n")
