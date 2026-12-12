"""Compare adaptive packed reconstruction with every exact new vertex coefficient.

Session sess-20261211-2255-82f0. Uses no numerical solver or repeated RREF.
The independent expected values are the exact Fraction weights in the new
candidate certificate. Intermediate scalar digits are not independently rebuilt
on this all-leaf run; all packed divisions and every final expected Fraction
are checked. This is a complete data-computation preflight, not a
Lean kernel verdict or a substitute for either full-domain rational checker.
"""
from pathlib import Path
from fractions import Fraction as F
from functools import reduce, lru_cache
from math import gcd, lcm
import hashlib
import json
import time

import bareiss_probe_82f0 as B
import adaptive_packed_bareiss_probe_82f0 as P
import compress_common_grid as C

HERE = Path(__file__).resolve().parent
OWNED = HERE.parent
PACKET_SHA = "c8e077ab4a307349f6fe6da8dc02903334de969418cebc823b5cbe8bfd4df9c2"
REPORT_SHA = "74e6234ea175921594bffc3e2ddf775683f504998ccc3e9e88cb689c0b7bdf4a"


def main():
    started = time.perf_counter()
    packet_raw = (OWNED / "search/full-2-5/full-2-5-vertices.json").read_bytes()
    report_raw = (HERE / "full-2-5-vertices-report.json").read_bytes()
    assert hashlib.sha256(packet_raw).hexdigest() == PACKET_SHA
    assert hashlib.sha256(report_raw).hexdigest() == REPORT_SHA
    source = OWNED.parents[2] / "lemmas/E128Session82f0/Compact/ReconstructPackedArithmetic.lean"
    assert hashlib.sha256(source.read_bytes()).hexdigest() == 'b3b70f3c7ba39215e4f32a7df95d8f0631ae3849182056952591a7983c72e4ed'
    prior = json.loads(report_raw)
    packet = json.loads(packet_raw)
    G = C.G
    rows = [(tuple(-x for x in G.bits(mask)), -F(2, 5)) for mask in G.MAXIMAL]
    rows.append((tuple(int(v in G.HEAVY) for v in G.LABELS), F(1, 2)))
    target = tuple(x / 25 for x in C.product(G.ONE, G.ONE))
    energy = lru_cache(None)(C.energy)
    verified = []

    def visit(node):
        if node[0] == "b":
            _, a, b, ge, le = node
            rows.append((tuple(a), F(b))); visit(ge)
            rows[-1] = (tuple(-x for x in a), -F(b)); visit(le)
            rows.pop()
            return
        assert node[0] == "q"
        index = len(verified)
        tick = time.perf_counter()
        item = prior["leaves"][index]
        assert item["leaf_index"] == index and item["status"] == "unique_exact_vertex"
        assert hashlib.sha256(B.canonical(node)).hexdigest() == item["candidate_leaf_sha256"]
        terms, halves, squares = node[1]
        normals = G.EYE + tuple(tuple(F(x) - b for x in a) for a, b in rows)
        cols = [C.product(normals[i], normals[j]) for i, j, _ in terms]
        cols += [C.product(tuple(map(F, a)), tuple(map(F, a))) for a, _ in squares]
        cols += [energy(h[0], h[1]) for h in halves]
        expected = [F(t[2]) for t in terms] + [F(s[1]) for s in squares] + [F(h[2]) for h in halves]
        zero_mask = int(item["zero_coefficient_bitmask"])
        assert 0 <= zero_mask < (1 << 91)
        matrix = []
        for k, rhs in enumerate(target):
            if not (zero_mask >> k) & 1:
                continue
            row = [col[k] for col in cols] + [rhs]
            den = lcm(*(x.denominator for x in row))
            integral = [int(x * den) for x in row]
            common = reduce(gcd, integral)
            assert common > 0
            matrix.append([x // common for x in integral])
        n = len(expected)
        matrix.append([int(i >= len(terms) + len(squares)) for i in range(n)] + [1])
        den, nums, packed = P.solve(matrix, n)
        assert [F(x, den) for x in nums] == expected
        assert den == lcm(*(v.denominator for v in expected))
        verified.append({"leaf_index": index, "variables": n, "rows": len(matrix),
                         "matrix_sha256": hashlib.sha256(B.canonical(matrix)).hexdigest(),
                         "output_sha256": hashlib.sha256(B.canonical([den, nums])).hexdigest(),
                         "every_value_equals_expected": True, "every_division_exact": True,
                         "packed_row_updates": packed["packed_row_updates"], "rebase_digits": packed["rebase_digits"],
                         "largest_encoded_bits": packed["largest_encoded_bits"], "widenings": packed["widenings"],
                         "elapsed_seconds": time.perf_counter() - tick})
        if len(verified) % 100 == 0:
            print(json.dumps({"verified": len(verified), "elapsed_seconds": time.perf_counter() - started}), flush=True)

    visit(packet["tree"])
    assert len(verified) == 1694
    report = {"kind": "ALL_VERTEX_ADAPTIVE_PACKED_BAREISS_EXACT_VALUE_PREFLIGHT",
              "session_id": "sess-20261211-2255-82f0", "packet_sha256": PACKET_SHA,
              "vertex_report_sha256": REPORT_SHA, "lean_arithmetic_source_sha256": hashlib.sha256(source.read_bytes()).hexdigest(),
              "source_bindings": [{"path": str(p), "sha256": hashlib.sha256(p.read_bytes()).hexdigest()}
                                  for p in (Path(__file__), Path(P.__file__), Path(B.__file__), Path(C.__file__), Path(G.__file__))],
              "every_original_fraction_weight_recovered": True,
              "every_elimination_and_backsolve_division_exact": True,
              "leaves": verified, "total_packed_row_updates": sum(x["packed_row_updates"] for x in verified),
              "total_rebase_digits": sum(x["rebase_digits"] for x in verified),
              "maximum_encoded_bits": max(x["largest_encoded_bits"] for x in verified),
              "all_original_final_weights_checked": True, "all_scalar_intermediate_digits_rechecked": False,
              "elapsed_seconds": time.perf_counter() - started,
              "lean_acceptance": False, "kernel_runtime_tested": False}
    output = HERE / "packed-bareiss-all-vertices.json"
    output.write_text(json.dumps(report, sort_keys=True, indent=2) + "\n")
    print(json.dumps({"status": "all1694_exact_packed_value_reconstructions_passed",
                      "report": str(output), "report_sha256": hashlib.sha256(output.read_bytes()).hexdigest(),
                      "total_packed_row_updates": report["total_packed_row_updates"],
                      "total_rebase_digits": report["total_rebase_digits"],
                      "maximum_encoded_bits": report["maximum_encoded_bits"],
                      "elapsed_seconds": report["elapsed_seconds"]}), flush=True)


if __name__ == "__main__":
    main()
