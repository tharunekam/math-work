"""Verify the sparse-half proof and all 76 source maps using Python's standard library."""
import hashlib
import json
import lzma
from pathlib import Path
import subprocess
import sys
import tempfile

from verify_transfer import check as verify_transfer

HERE = Path(__file__).resolve().parent

def describe(tree):
    if tree[0] == "r":
        return (1, 0, 0)
    _, _, _, ge, le = tree
    a, b, x = describe(ge)
    c, d, y = describe(le)
    return (a + c, b + d + 1, max(x, y) + 1)

def main():
    compressed = (HERE / "certificate.json.xz").read_bytes()
    raw = lzma.decompress(compressed)
    with tempfile.TemporaryDirectory() as temp:
        path = Path(temp) / "certificate.json"
        path.write_bytes(raw)
        completed = subprocess.run(
            [sys.executable, str(HERE / "verify_rlt.py"), "--graph", str(HERE / "graph.json"),
             "--heavy", "7,1,0,9", "--alpha", "2/5", "--order", "0,1", "--certificate", str(path)],
            check=True, capture_output=True, text=True,
        )
    proof = json.loads(completed.stdout)
    leaves, splits, depth = describe(json.loads(raw)["tree"])
    records = proof["leaves"]
    assert len(records) == leaves
    assert proof["sha256"] == hashlib.sha256(raw).hexdigest()
    assert proof["alpha"] == "2/5" and proof["order_assumptions"] == [[0, 1]]
    assert proof["vertices"] == list(range(11)) and proof["heavy"] == [0, 1, 7, 9]
    receipt = {
        "certificate_sha256": proof["sha256"], "xz_sha256": hashlib.sha256(compressed).hexdigest(),
        "certificate_bytes": len(raw), "xz_bytes": len(compressed), "leaves": leaves,
        "splits": splits, "maximum_depth": depth,
        "feasible_half_occurrences": sum(leaf["feasible_halves"] for leaf in records),
        "product_multiplier_occurrences": sum(leaf["product_multipliers"] for leaf in records),
        "quadratic_coefficients_checked": 66 * leaves,
        "source_transfer": verify_transfer(),
    }
    print(json.dumps(receipt, indent=2))

if __name__ == "__main__":
    main()
