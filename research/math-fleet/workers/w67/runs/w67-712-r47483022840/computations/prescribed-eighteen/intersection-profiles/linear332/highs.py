"""Find nonnegative separating inequalities and verify every integer multiplier."""
import argparse
import json
from pathlib import Path
import subprocess

from scipy.optimize import linprog
from scipy.sparse import coo_matrix


def certificate(b, caps, rows):
    n = len(caps)
    ri, ci, data = [], [], []
    for i, row in enumerate(rows):
        for j, a in zip(row[::2], row[1::2]):
            ri.append(i)
            ci.append(j)
            data.append(a)
        ri.append(i)
        ci.append(n)
        data.append(-1)
    mat = coo_matrix((data, (ri, ci)), shape=(len(b), n + 1)).tocsr()
    res = linprog([0] * n + [1], A_ub=mat, b_ub=b, bounds=(0, None),
                  method="highs-ds")
    if not res.success:
        raise RuntimeError(res.message)
    if res.fun <= 1e-8:
        return None
    for scale in (10**6, 10**8, 10**10):
        terms = [[i, round(-scale * float(v))]
                 for i, v in enumerate(res.ineqlin.marginals)
                 if round(-scale * float(v)) > 0]
        value = 0
        residual = [0] * n
        for i, multiplier in terms:
            value += multiplier * b[i]
            for j, a in zip(rows[i][::2], rows[i][1::2]):
                residual[j] -= multiplier * a
        value += sum(cap * max(0, x) for cap, x in zip(caps, residual))
        if value < 0:
            return {"upper_zero": str(value), "terms": terms}
    raise RuntimeError("Floating separation did not yield an exact certificate")


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("shard", type=int)
    parser.add_argument("receipt", type=Path)
    args = parser.parse_args()
    root = Path(__file__).resolve().parent
    shapes_path = root / "shapes.json"
    shapes = json.loads(shapes_path.read_text())
    if not 0 <= args.shard < 16 or len(shapes) != 4727:
        raise ValueError("Unexpected index or marked configuration count")
    with subprocess.Popen(["node", str(root / "model-stream.cjs")],
                          stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True) as child:
        with args.receipt.open("w") as receipt:
            for i in range(300 * args.shard, min(300 * (args.shard + 1), len(shapes))):
                record = {"index": i, "status": "RELAXATION_FEASIBLE"}
                for stage in ("coarse", "full"):
                    child.stdin.write(json.dumps([i, stage]) + "\n")
                    child.stdin.flush()
                    line = child.stdout.readline()
                    if not line:
                        raise RuntimeError("Model generator exited before returning the matrix")
                    cert = certificate(*json.loads(line))
                    if cert:
                        record = {"index": i, "stage": stage, "status": "EXCLUDED", **cert}
                        break
                receipt.write(json.dumps(record, separators=(",", ":")) + "\n")
                receipt.flush()
        child.stdin.close()
        if child.wait():
            raise RuntimeError("Model generator failed")
    print(f"Completed marked configuration shard {args.shard}", flush=True)


if __name__ == "__main__":
    main()
