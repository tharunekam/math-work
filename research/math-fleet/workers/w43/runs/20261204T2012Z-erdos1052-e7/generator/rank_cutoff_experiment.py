"""Rank-only cutoff packing experiment on frozen v9 closed subtrees.

No claim about the open root or Lean verification. The Python verifier checks
the same old surviving primes and the sharp guard at each recoded cutoff.
"""
import argparse
from collections import Counter
import hashlib
import io
import json
import math
from pathlib import Path
import tarfile
import time

from durable_sharp_v9_residue import Model
from quantized_cutoff_exact import round_cutoff

BASE = Path(__file__).resolve().parent
T = 5


def sha(b):
    return hashlib.sha256(b).hexdigest()


class Bits:
    """Sequence of zero/one bits written in that order into bytes, LSB first."""
    def __init__(self):
        self.data = bytearray()
        self.n = 0

    def bit(self, x):
        if self.n % 8 == 0:
            self.data.append(0)
        if x:
            self.data[self.n // 8] |= 1 << (self.n % 8)
        self.n += 1

    def field(self, x, width):
        assert 0 <= x < 1 << width
        for i in range(width):
            self.bit((x >> i) & 1)

    def gamma(self, x):
        assert x >= 1
        w = x.bit_length() - 1
        for _ in range(w):
            self.bit(0)
        self.bit(1)
        self.field(x - (1 << w), w)

    def emit(self, k, explicit):
        # Rank k<T: k zeroes, then 1. Larger ranks and explicit fallback start
        # with T zeroes; following bit 1 means gamma(k-T+1), 0 means explicit.
        for _ in range(min(k, T) if explicit is None else T):
            self.bit(0)
        if explicit is None:
            self.bit(1)
            if k >= T:
                self.gamma(k - T + 1)
        else:
            self.bit(0)
            mantissa, exponent = explicit
            self.bit(mantissa != 0)
            if mantissa:
                self.field(mantissa, 8)
                self.field(exponent, 6)


def decode_codes(payload, count):
    at = 0

    def take():
        nonlocal at
        r = (payload[at // 8] >> (at % 8)) & 1
        at += 1
        return r

    def field(n):
        return sum(take() << i for i in range(n))

    for _ in range(count):
        k = 0
        while k < T and not take():
            k += 1
        if k < T:
            yield (k, None, at)
        elif take():
            w = 0
            while not take():
                w += 1
            yield (T + (1 << w) + field(w) - 1, None, at)
        else:
            yield (None, (field(8), field(6)) if take() else (0, 0), at)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--first", type=int, default=0, help="first preorder id, inclusive")
    ap.add_argument("--stop", type=int, required=True, help="preorder id limit, exclusive")
    args = ap.parse_args()
    assert 0 <= args.first < args.stop <= 100000
    outbase = BASE / f"v9_rank_{args.first}_{args.stop}"
    assert not outbase.with_suffix(".json").exists()
    mf = BASE / "v9_100000.manifest.json"
    archive = BASE / "v9_high_100000.tar.gz"
    manifest = json.loads(mf.read_text())
    assert sha(archive.read_bytes()) == next(x["sha256"] for x in manifest["durable_files"]
                                              if x["path"] == "generator/" + archive.name)
    member_sha = {p["path"]: p["sha256"] for p in manifest["archive_members"]}
    rows = {}
    cp = None
    with tarfile.open(archive, "r:gz") as tf:
        for m in tf:
            if not (m.name.endswith("/checkpoint.json") or "/chunks/sealed" in m.name):
                continue
            buf = tf.extractfile(m).read()
            assert sha(buf) == member_sha[m.name]
            if m.name.endswith("/checkpoint.json"):
                cp = json.loads(buf)
            else:
                for line in io.BytesIO(buf):
                    row = json.loads(line)
                    if row["id"] < args.stop:
                        rows[row["id"]] = row
    assert cp["entered_nodes"] == 100000
    source = cp["config"]["source"]
    for k, p in (("arith", "SevenArith.snapshot.lean"), ("model", "sharp_model_base.py"),
                 ("driver", "durable_sharp_v9_residue.py"), ("residue_tables", "residue_potentials.json")):
        assert sha((BASE / p).read_bytes()) == source[k]
    pending = {f["id"]: f for f in cp["frames"]}
    model = Model("high", (BASE / "SevenArith.snapshot.lean").read_text(),
                  2**21, 7, 16, 8, True, True, mersenne_odd_tail=True,
                  mersenne_window=True, reserved_none=True, residue_modulus=1155)
    work = Counter()
    timing = Counter()
    by_degree = Counter()
    fallback_rows = []
    hold = []
    output = Bits()
    selected = [x for x in json.loads((BASE / "v9_100000.frontier.json").read_text())
                ["largest_disjoint_complete_subtrees"]
                if args.first <= x["id"] and x["id"] + x["subtree_nodes"] <= args.stop]
    ranges = [(x["id"], x["id"] + x["subtree_nodes"]) for x in selected]
    bounds = {}
    starts = {s for s, _ in ranges}
    ends = {e - 1 for _, e in ranges}
    oldbits = 0
    state_digest = hashlib.sha256()
    verified_digest = hashlib.sha256()
    start = time.monotonic()
    for rid in sorted(k for k in rows if args.first <= k):
        row = rows[rid]
        X = []
        current = row
        while current["parent"] is not None:
            X.append(current["incoming_prime"])
            pid = current["parent"]
            current = rows[pid] if pid in rows else pending[pid]
        X += [23, 137, 547]
        if rid in starts:
            bounds[rid] = {"bit_start": output.n, "old_bits_start": oldbits}
        N, old_U = row["N"], row["U"]
        expected = [p for p, _ in row["children"]]
        k = len(expected)
        params = model.params(X)
        S, Z, O, _ = params
        known = {p for p in X if N <= p}
        state_digest.update((json.dumps([rid, X, N, old_U, expected], separators=(",", ":"))+"\n").encode())
        by_degree[k] += 1
        oldbits += 1 if old_U == N else 15
        old_calls = model.candidates
        next_U = None
        if k == 0 and N >= 5:
            t = time.monotonic()
            if model.sharp(X, params, N, 16*N):
                next_U = N
                work["rank0_N_pass"] += 1
            else:
                work["rank0_N_fail"] += 1
            timing["rank0_N_sharp"] += time.monotonic()-t
        explicit = None
        if next_U is None:
            t = time.monotonic()
            h = max(5, N)
            while True:
                work["rough_guard_calls"] += 1
                if model.rough(params, h):
                    break
                h *= 2
            H = round_cutoff(N, h, 8)
            timing["construct_H"] += time.monotonic()-t
            assert H >= old_U
            t = time.monotonic()
            before = model.candidates
            broad = [p for p in model.range_candidates(X, O, S, N, H)
                     if not model.skip(p, known, S, Z)]
            work["candidates_in_H_before_filter"] += model.candidates - before
            work["candidates_in_H_after_filter"] += len(broad)
            work["nodes_using_H"] += 1
            timing["enumerate_H_and_filter"] += time.monotonic()-t
            assert broad[:k] == expected
            next_U = broad[k] if k < len(broad) else H
            assert old_U <= next_U
            t = time.monotonic()
            if not model.sharp(X, params, next_U, 16*next_U):
                explicit = row["cutoff_mantissa"], row["cutoff_exponent"]
                fallback_rows.append([rid, k, old_U, next_U])
                next_U = old_U
                assert model.sharp(X, params, next_U, 16*next_U)
            timing["guard_at_boundary_and_fallback"] += time.monotonic()-t
        work["rank_U_unchanged" if next_U == old_U else "rank_U_changed"] += 1
        # Recompute literal child coverage at decoded U, independently of the
        # broad-list prefix comparison. This is the existing driver operation.
        t = time.monotonic()
        got = [p for p in model.range_candidates(X, O, S, N, next_U)
               if not model.skip(p, known, S, Z)]
        timing["confirm_final_coverage"] += time.monotonic()-t
        assert got == expected, (rid, got, expected)
        output.emit(k, explicit)
        hold.append((k if explicit is None else None, explicit))
        verified_digest.update((json.dumps([rid, next_U, got], separators=(",", ":"))+"\n").encode())
        if rid in ends:
            key = next(s for s, e in ranges if e-1 == rid)
            bounds[key].update(bit_length=output.n-bounds[key]["bit_start"],
                               old_bits=oldbits-bounds[key]["old_bits_start"])
    elapsed = time.monotonic()-start
    assert len(hold) > 0
    for expected_code, (k, explicit, at) in zip(hold, decode_codes(output.data, len(hold)), strict=True):
        assert expected_code == (k, explicit)
    assert at == output.n
    outbase.with_suffix(".bin").write_bytes(output.data)
    report = {
        "scope": "Arithmetic recoding in deterministic preorder of saved CLOSED rows only; not a full tree or Lean proof",
        "lean_verified": False, "kernel_cost_measured": False,
        "manifest_sha256": sha(mf.read_bytes()), "archive_sha256": sha(archive.read_bytes()),
        "source_sha256": {p: sha((BASE/p).read_bytes()) for p in
                          ("rank_cutoff_experiment.py", "durable_sharp_v9_residue.py",
                           "quantized_cutoff_exact.py", "sharp_model_base.py",
                           "residue_potentials.json", "SevenArith.snapshot.lean")},
        "first_preorder_id": args.first, "stop_preorder_id": args.stop, "closed_rows": len(hold),
        "input_state_sha256": state_digest.hexdigest(), "decoded_U_children_sha256": verified_digest.hexdigest(),
        "all_decoded_cutoffs_sharp_pass": True, "all_child_lists_identical": True,
        "python_code_roundtrip": True, "explicit_fallbacks": len(fallback_rows),
        "first_20_fallbacks": fallback_rows[:20], "degree_histogram": dict(sorted(by_degree.items())),
        "prefix_escape_threshold": T, "old_fixed_field_bits": oldbits, "payload_bits": output.n,
        "payload_bytes": len(output.data), "payload_sha256": sha(output.data),
        "decimal_nat_digits_upper": math.ceil((output.n + 1)*30103/100000)+1,
        "subtrees": [dict(x, **bounds[x["id"]]) for x in selected],
        "work": dict(work), "timings_seconds": dict(timing), "total_arithmetic_seconds": elapsed,
        "sharp_tests": model.tested, "raw_candidate_operations": model.candidates,
        "peak_rss_not_measured": True,
    }
    outbase.with_suffix(".json").write_text(json.dumps(report, indent=2)+"\n")
    print(json.dumps({k: report[k] for k in ("closed_rows", "explicit_fallbacks", "payload_bytes",
                     "payload_bits", "old_fixed_field_bits", "decimal_nat_digits_upper",
                     "sharp_tests", "total_arithmetic_seconds")}, indent=2))


if __name__ == "__main__":
    main()
