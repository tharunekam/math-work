#!/usr/bin/env python3
"""Durable, bounded postorder certificate generation for the claimed e7 target.

The mathematical search model is the frozen, credited sharp_model_base.py.
This driver supplies persistence, complete pending continuations, exact source
identity, and bounded batches. Its output remains UNVERIFIED until Lean checks
the corresponding computational certificate and soundness theorem.

Each completed node is written once in postorder. The checkpoint retains every
active frame and every unvisited sibling, so a node limit loses no committed
subtree. Files named sealed*.jsonl are immutable after their SHA is recorded.
"""
from __future__ import annotations

import argparse
from datetime import datetime, timezone
from fractions import Fraction
import hashlib
import json
import math
import os
from pathlib import Path
import signal
import time

from sharp_model_base import Search, LimitReached, valuation3


HERE = Path(__file__).resolve().parent
STOP = False


def stop_requested(_sig, _frame):
    global STOP
    STOP = True


def sha(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def atomic_json(path: Path, value):
    tmp = path.with_suffix(path.suffix + ".new")
    with tmp.open("w") as f:
        json.dump(value, f, separators=(",", ":"))
        f.write("\n")
        f.flush()
        os.fsync(f.fileno())
    os.replace(tmp, path)


def varint_bytes(n: int) -> int:
    assert n >= 0
    return max(1, (n.bit_length() + 6) // 7)


class Model(Search):
    def __init__(self, mode, arith, seed_modulus, budget, window_multiplier,
                 mantissa_bits, reserved_slot, three_path_mod3=False,
                 zero_mod5=False, mersenne_odd_tail=False, mersenne_window=False,
                 terminal_packing=False, reserved_singleton=False, reserved_none=False,
                 residue_modulus=0):
        super().__init__("high" if mode == "odd" else mode, 10**18, arith,
                         enhanced=False, fermat=True)
        self.requested_mode = mode
        self.seed_modulus = seed_modulus
        self.budget = budget
        self.window_multiplier = window_multiplier
        self.mantissa_bits = mantissa_bits
        self.reserved_slot = reserved_slot
        self.three_path_mod3 = three_path_mod3
        self.zero_mod5 = zero_mod5
        self.mersenne_odd_tail = mersenne_odd_tail
        self.mersenne_window = mersenne_window
        self.terminal_packing = terminal_packing
        self.reserved_singleton = reserved_singleton
        self.reserved_none = reserved_none
        self.residue_modulus = residue_modulus
        self.residue_alpha = (json.loads((HERE / 'residue_potentials.json').read_text())
                              ['tables'][str(residue_modulus)]['alpha'] if residue_modulus else {})

    def residue_potential(self, p):
        # The frozen table consists of exact supersolutions to a finite family
        # of edge inequalities. Its soundness is not yet formalized in Lean.
        baseline = ((2 * (p + 1), 2 * p - 1) if p % 3 == 2 else (p + 1, p - 1))
        alpha = self.residue_alpha.get(str(p % self.residue_modulus))
        if alpha is None:
            return baseline
        d, k = alpha
        candidate = k * (p + 1), k * p - d
        return (candidate if candidate[0] * baseline[1] <= baseline[0] * candidate[1]
                else baseline)

    def packed_terminals(self, roots, capacity, ps, V):
        # Unverified arithmetic prototype based on the accepted allocation
        # invariant. Actual terminal endpoint masks are disjoint, and actual
        # three-adic charges have sum <=capacity.
        bv = Fraction(V + 1, V - 1)
        hv = Fraction(2 * (V + 1), 2 * V - 1) if self.three_path_mod3 else bv
        groups = {}
        for p in ps:
            mask = sum(1 << i for i, r in enumerate(roots) if (p + 1) % r == 0)
            charge = valuation3(p + 1)
            if mask == 0 and charge == 0:
                continue
            assert charge <= capacity
            weight = (Fraction(*self.zero_potential(p)) if self.zero_mod5 and capacity == 0
                      else Fraction(*self.residue_potential(p)) if self.residue_modulus
                      else Fraction(2 * (p + 1), 2 * p - 1)
                      if self.three_path_mod3 and charge else Fraction(p + 1, p - 1))
            ratio = weight / (bv**mask.bit_count() * hv**charge)
            if ratio > max(Fraction(1), groups.get((mask, charge), 0)):
                groups[mask, charge] = ratio
        best = {(0, 0): Fraction(1)}
        for used in range(2**len(roots)):
            for spent in range(capacity + 1):
                old = best.get((used, spent))
                if old is None:
                    continue
                for (mask, charge), ratio in groups.items():
                    if used & mask or spent + charge > capacity:
                        continue
                    key = used | mask, spent + charge
                    candidate = old * ratio
                    if candidate > best.get(key, 0):
                        best[key] = candidate
        return bv**len(roots) * hv**capacity * max(best.values())

    @staticmethod
    def zero_potential(p):
        # Ordinary-mathematics prototype only; not yet a Lean checker rule.
        # For primes p == 1 (mod 3), each remaining edge quotient is 2 (mod 6).
        # The exact mod-5 path potential is (p+1)/(p-alpha[p%5]), with
        # alpha[1]=1, alpha[2]=4/7, alpha[3]=1/7, alpha[4]=11/14.
        k, d = {1: (1, 1), 2: (7, 4), 3: (7, 1), 4: (14, 11)}.get(p % 5, (1, 1))
        return k * (p + 1), k * p - d

    @staticmethod
    def max_ratio(values):
        answer = None
        for numerator, denominator in values:
            assert denominator > 0
            if answer is None or numerator * answer[1] > answer[0] * denominator:
                answer = numerator, denominator
        assert answer is not None
        return answer

    def seed(self, p):
        return self.requested_mode == "high" and p % 3 == 2 and p % self.seed_modulus == 1

    def params(self, X):
        S, Z, O, c = super().params(X)
        if self.requested_mode == "odd":
            c -= 1
            assert c >= 0
        return S, Z, O, c

    def range_candidates(self, X, O, S, N, U):
        if self.requested_mode != "odd":
            return super().range_candidates(X, O, S, N, U)
        # The odd-a bridge must prove the stricter global successor budget≤6.
        out = set()
        for j in range(7):
            factor = 3**j
            if factor * S % 3**7 == 0:
                continue
            prods = [1]
            for p in O:
                prods += [d * p for d in prods if d * p <= U // factor]
            if len(prods) > 65536:
                raise LimitReached("subset-count cap")
            for d in prods:
                w = factor * d
                lo = max(0, (N // w).bit_length() - 1) + 1
                hi = max(0, (U // w).bit_length() - 1) + 1
                for b in range(lo, hi):
                    p = 2**b * w - 1
                    assert N <= p < U
                    out.add(p)
        self.candidates += len(out)
        return sorted(out)

    def sharp(self, X, params, L, V):
        reserve = (self.reserved_slot and self.requested_mode == "high"
                   and not any(self.seed(p) for p in X))
        if not (reserve or self.three_path_mod3 or self.zero_mod5 or self.mersenne_odd_tail
                or self.mersenne_window or self.terminal_packing or self.residue_modulus):
            return super().sharp(X, params, L, V)
        self.tested += 1
        S, Z, O, c = params
        known = {p for p in X if L <= p}
        ps = [p for p in self.range_candidates(X, O, S, L, V)
              if not self.skip(p, known, S, Z)]
        first = lambda pred: next((p for p in ps if pred(p)), V)
        anchors = [first(lambda p, r=r: (p + 1) % r == 0) for r in O]
        no_open = lambda p: all((p + 1) % r for r in O)
        w3 = first(lambda p: no_open(p) and (p + 1) % 3 == 0)
        threes = ([w3] * max(0, c - 1) +
                  ([] if self.reserved_none else [max(w3, self.seed_modulus + 1)])
                  if reserve else [w3] * c)
        t = first(lambda p: no_open(p) and (p + 1) % 3 != 0)
        weights = [(w + 1, w - 1) for w in anchors]
        if self.residue_modulus:
            weights = [self.max_ratio([(V + 1, V - 1)] +
                        [self.residue_potential(p) for p in ps if (p + 1) % r == 0])
                       for r in O]
        if self.zero_mod5 and c == 0:
            # All actual remaining primes are 1 mod 3. Enumerated candidates
            # cover every possible root <V; those >=V retain the universal B(V)
            # bound. The maximum is necessary because this beta is not globally
            # monotone across residue classes.
            weights = [self.max_ratio([(V + 1, V - 1)] +
                        [self.zero_potential(p) for p in ps if (p + 1) % r == 0])
                       for r in O]
        three_weights = ([(2 * (w + 1), 2 * w - 1) for w in threes]
                         if self.three_path_mod3 else [(w + 1, w - 1) for w in threes])
        if self.residue_modulus:
            bound = self.max_ratio([(2 * (V + 1), 2 * V - 1)] +
                    [self.residue_potential(p) for p in ps if no_open(p) and (p + 1) % 3 == 0])
            for i in range(len(three_weights)):
                if not (reserve and not self.reserved_none and i == len(three_weights) - 1):
                    three_weights[i] = bound
        if reserve and self.reserved_singleton and not self.reserved_none:
            # Requires the seed-aware path bound: an actual seed has no supplier.
            # If it is a bottom, its path is a singleton; otherwise its charge
            # lies outside the bottom set. This is not a proved checker rule yet.
            w = threes[-1]
            three_weights[-1] = (w + 1, w)
        weights += three_weights
        tail = ((3 * (t + 1), 3 * t - 5) if self.mersenne_odd_tail
                else (t + 1, t - 3))
        if self.mersenne_window:
            # Every actual pure-two bottom <V appears in this deduplicated
            # candidate list. Retained composite candidates only increase the
            # product. The remaining actual roots are bounded by C4(V).
            small = [p for p in ps if no_open(p) and (p + 1) % 3 != 0]
            small_weights = ([self.residue_potential(p) for p in small] if self.residue_modulus
                             else [(p + 1, p - 1) for p in small])
            finite = (math.prod(w[0] for w in small_weights) * 3 * (V + 1),
                      math.prod(w[1] for w in small_weights) * (3 * V - 5))
            if finite[0] * tail[1] < tail[0] * finite[1]:
                tail = finite
        if self.terminal_packing:
            packed = self.packed_terminals(O, c, ps, V)
            ordinary = Fraction(math.prod(w[0] for w in weights), math.prod(w[1] for w in weights))
            if packed < ordinary:
                weights = [(packed.numerator, packed.denominator)]
        weights.append(tail)
        numerator = math.prod(w[0] for w in weights)
        denominator = math.prod(w[1] for w in weights)
        return ((self.pow256 + 1) * 2188 * S * numerator
                < 2 * self.pow256 * 2187 * Z * denominator)

    def cutoff(self, X, params, N):
        low = max(5, N)
        high = low
        while not self.rough(params, high):
            high *= 2
            if high.bit_length() > 512:
                raise LimitReached("cutoff bit cap")
        while low < high:
            mid = (low + high) // 2
            if self.sharp(X, params, mid, self.window_multiplier * mid):
                high = mid
            else:
                low = mid + 1
        if self.mantissa_bits and low > N:
            delta = low - N
            shift = max(0, delta.bit_length() - self.mantissa_bits)
            mantissa = (delta + 2**shift - 1) // 2**shift
            if mantissa.bit_length() > self.mantissa_bits:
                shift += 1
                mantissa = (delta + 2**shift - 1) // 2**shift
            low = N + mantissa * 2**shift
        if not self.sharp(X, params, low, self.window_multiplier * low):
            raise LimitReached("quantized cutoff failed its exact check")
        self.max_bits = max(self.max_bits, low.bit_length())
        return low, self.window_multiplier * low


class Driver:
    def __init__(self, args):
        self.args = args
        self.directory = args.output.resolve()
        self.directory.mkdir(parents=True, exist_ok=True)
        self.chunks = self.directory / "chunks"
        self.chunks.mkdir(exist_ok=True)
        self.checkpoint_path = self.directory / "checkpoint.json"
        self.current_path = self.chunks / "current.jsonl"
        self.source = {
            "driver": sha(Path(__file__)),
            "model": sha(HERE / "sharp_model_base.py"),
            "arith": sha(HERE / "SevenArith.snapshot.lean"),
            "residue_tables": sha(HERE / "residue_potentials.json"),
        }
        self.config = {
            "mode": args.mode,
            "seed_modulus": args.seed_modulus,
            "global_three_budget": 6 if args.mode == "odd" else 7,
            "fermat_bases": [2, 3, 5],
            "window_multiplier": args.window_multiplier,
            "cutoff_mantissa_bits": args.cutoff_mantissa_bits,
            "reserved_slot_tail": args.reserved_slot,
            "three_path_mod3": args.three_path_mod3,
            "zero_ledger_mod5": args.zero_mod5,
            "mersenne_odd_exponent_tail": args.mersenne_odd_tail,
            "mersenne_finite_window": args.mersenne_window,
            "terminal_resource_packing": args.terminal_packing,
            "reserved_seed_singleton": args.reserved_singleton,
            "reserved_seed_outside_three_bottoms": args.reserved_none,
            "global_residue_modulus": args.residue_modulus,
            "fixed257_preforced_chain": True,
            "source": self.source,
        }
        self.model = Model(args.mode, (HERE / "SevenArith.snapshot.lean").read_text(),
                           args.seed_modulus, self.config["global_three_budget"],
                           args.window_multiplier, args.cutoff_mantissa_bits, args.reserved_slot,
                           args.three_path_mod3, args.zero_mod5, args.mersenne_odd_tail,
                           args.mersenne_window, args.terminal_packing,
                           args.reserved_singleton, args.reserved_none, args.residue_modulus)
        self.prior_metrics = {}
        self.journal = None
        self.last_save = time.monotonic()
        self.closed_since_save = 0
        if self.checkpoint_path.exists():
            self.state = json.loads(self.checkpoint_path.read_text())
            if self.state["config"] != self.config:
                raise RuntimeError("Checkpoint algorithm/source/configuration differs; use a fresh output directory")
            self.prior_metrics = self.state.get("metrics", {})
            pending = self.state.get("pending_seal")
            if pending:
                destination = self.chunks / pending["file"]
                if not destination.exists():
                    if not self.current_path.exists() or sha(self.current_path) != pending["sha256"]:
                        raise RuntimeError("Incomplete chunk-seal transaction has inconsistent bytes")
                    os.replace(self.current_path, destination)
                if sha(destination) != pending["sha256"]:
                    raise RuntimeError("Sealed chunk hash mismatch during recovery")
                self.state["sealed_chunks"].append(pending)
                self.state["current_log_nodes"] = 0
                self.state["current_log_bytes"] = 0
                self.state.pop("pending_seal")
            committed = self.state["current_log_bytes"]
            if self.current_path.exists() and self.current_path.stat().st_size > committed:
                # Only an uncommitted tail after the last atomic checkpoint can
                # be present here. Preserve it for audit before replaying it.
                data = self.current_path.read_bytes()
                orphan = self.chunks / ("uncommitted-" + str(time.time_ns()) + ".jsonl")
                orphan.write_bytes(data[committed:])
                with self.current_path.open("r+b") as f:
                    f.truncate(committed)
            if committed and (not self.current_path.exists() or self.current_path.stat().st_size != committed):
                raise RuntimeError("Checkpoint journal is missing or truncated")
        else:
            X = [23, 137, 547]
            if args.mode == "five":
                X = [5] + X
            elif args.mode == "seventeen":
                X = [17] + X
            elif args.mode == "fermat257":
                X = [11, 43, 257] + X
            self.state = {
                "format": 1,
                "config": self.config,
                "status": "IN_PROGRESS_UNVERIFIED",
                "initial_X": X,
                "initial_N": 3,
                "next_id": 1,
                "entered_nodes": 0,
                "closed_nodes": 0,
                "frames": [self.frame(0, X, 3, None, None, 0)],
                "sealed_chunks": [],
                "current_log_bytes": 0,
                "current_log_nodes": 0,
                "trace_chain": "0" * 64,
                "root_result": None,
                "metrics": {},
                "total_run_seconds": 0,
            }
        self.journal = self.current_path.open("a")
        self.started = time.monotonic()
        self.entered_at_start = self.state["entered_nodes"]
        self.save()

    @staticmethod
    def frame(i, X, N, parent, prime, depth):
        return {"id": i, "X": X, "N": N, "parent": parent,
                "incoming_prime": prime, "depth": depth, "initialized": False}

    def metrics(self):
        cumulative = ["sharp_tests", "candidate_enumerations", "fermat_rejections"]
        now = {"sharp_tests": self.model.tested,
               "candidate_enumerations": self.model.candidates,
               "fermat_rejections": self.model.fermat_rejections,
               "max_depth": self.model.max_depth,
               "max_cutoff_bits": self.model.max_bits,
               "max_open_roots": self.model.max_roots}
        return {k: self.prior_metrics.get(k, 0) + v if k in cumulative
                else max(self.prior_metrics.get(k, 0), v) for k, v in now.items()}

    def save(self):
        self.journal.flush()
        os.fsync(self.journal.fileno())
        self.state["current_log_bytes"] = self.current_path.stat().st_size
        self.state["metrics"] = self.metrics()
        self.state["updated_utc"] = datetime.now(timezone.utc).isoformat()
        self.state["elapsed_this_invocation"] = time.monotonic() - self.started
        atomic_json(self.checkpoint_path, self.state)
        summary = {k: self.state[k] for k in (
            "status", "entered_nodes", "closed_nodes", "root_result", "metrics",
            "trace_chain", "updated_utc", "total_run_seconds", "elapsed_this_invocation")}
        summary["pending_frames"] = len(self.state["frames"])
        summary["sealed_chunks"] = len(self.state["sealed_chunks"])
        summary["mode"] = self.args.mode
        summary["lean_verified"] = False
        atomic_json(self.directory / "progress.json", summary)
        self.last_save = time.monotonic()
        self.closed_since_save = 0

    def seal(self):
        if not self.state["current_log_nodes"]:
            return
        self.journal.flush()
        os.fsync(self.journal.fileno())
        index = len(self.state["sealed_chunks"])
        destination = self.chunks / f"sealed{index:05d}.jsonl"
        pending = {
            "file": destination.name, "sha256": sha(self.current_path),
            "bytes": self.current_path.stat().st_size,
            "node_count": self.state["current_log_nodes"],
        }
        # The checkpoint records intent before the rename. Recovery can safely
        # finish either side of this two-phase seal transaction.
        self.state["pending_seal"] = pending
        self.save()
        self.journal.close()
        os.replace(self.current_path, destination)
        self.state["sealed_chunks"].append(pending)
        self.state.pop("pending_seal")
        self.state["current_log_nodes"] = 0
        self.state["current_log_bytes"] = 0
        self.journal = self.current_path.open("a")
        self.save()

    def enter(self, frame):
        X, N = frame["X"], frame["N"]
        self.model.max_depth = max(self.model.max_depth, frame["depth"])
        params = self.model.params(X)
        U, V = self.model.cutoff(X, params, N)
        S, Z, O, _c = params
        known = {p for p in X if N <= p}
        children = [p for p in self.model.range_candidates(X, O, S, N, U)
                    if not self.model.skip(p, known, S, Z)]
        frame.update(initialized=True, U=U, V=V, candidates=children,
                     next_child=0, children=[])
        self.state["entered_nodes"] += 1
        trace = json.dumps([X, N, U, V], separators=(",", ":"))
        self.state["trace_chain"] = hashlib.sha256(
            bytes.fromhex(self.state["trace_chain"]) + trace.encode()).hexdigest()

    def close(self, frame):
        children = frame["children"]
        previous = frame["N"] - 1
        packed_size = varint_bytes(len(children) + 1) + varint_bytes(frame["U"] - frame["N"])
        subtree_nodes = 1
        height = 1
        for child in children:
            packed_size += varint_bytes(child["prime"] - previous - 1) + child["packed_bytes"]
            previous = child["prime"]
            subtree_nodes += child["subtree_nodes"]
            height = max(height, 1 + child["height"])
        record = {
            "id": frame["id"], "parent": frame["parent"],
            "incoming_prime": frame["incoming_prime"],
            "N": frame["N"], "U": frame["U"], "V": frame["V"],
            "children": [[c["prime"], c["id"]] for c in children],
            "packed_bytes": packed_size, "subtree_nodes": subtree_nodes, "height": height,
        }
        if self.args.cutoff_mantissa_bits:
            delta = frame["U"] - frame["N"]
            shift = max(0, delta.bit_length() - self.args.cutoff_mantissa_bits)
            mantissa = delta >> shift
            assert delta == mantissa * 2**shift
            record["cutoff_mantissa"] = mantissa
            record["cutoff_exponent"] = shift
        self.journal.write(json.dumps(record, separators=(",", ":")) + "\n")
        self.state["closed_nodes"] += 1
        self.state["current_log_nodes"] += 1
        self.closed_since_save += 1
        self.state["frames"].pop()
        result = {"id": frame["id"], "prime": frame["incoming_prime"],
                  "packed_bytes": packed_size, "subtree_nodes": subtree_nodes, "height": height}
        if self.state["frames"]:
            self.state["frames"][-1]["children"].append(result)
        else:
            self.state["root_result"] = result
            self.state["status"] = "COMPLETE_UNVERIFIED"

    def run(self):
        reason = None
        try:
            if self.state["status"] == "COMPLETE_UNVERIFIED":
                return
            self.state["status"] = "IN_PROGRESS_UNVERIFIED"
            while self.state["frames"]:
                if STOP:
                    reason = "signal"
                    break
                if time.monotonic() - self.started >= self.args.max_seconds:
                    reason = "time budget"
                    break
                if self.state["entered_nodes"] - self.entered_at_start >= self.args.max_new_nodes:
                    reason = "node budget"
                    break
                frame = self.state["frames"][-1]
                if not frame["initialized"]:
                    self.enter(frame)
                if frame["next_child"] < len(frame["candidates"]):
                    prime = frame["candidates"][frame["next_child"]]
                    frame["next_child"] += 1
                    i = self.state["next_id"]
                    self.state["next_id"] += 1
                    self.state["frames"].append(self.frame(
                        i, [prime] + frame["X"], prime + 1, frame["id"], prime, frame["depth"] + 1))
                else:
                    self.close(frame)
                if self.state["current_log_nodes"] >= self.args.chunk_nodes:
                    self.seal()
                elif self.closed_since_save >= 256 or time.monotonic() - self.last_save >= 20:
                    self.save()
            if self.state["frames"]:
                self.state["status"] = "CHECKPOINTED_INCOMPLETE"
            self.state["stop_reason"] = reason
        except LimitReached as exc:
            self.state["status"] = "RESOURCE_BOUND_REACHED"
            self.state["stop_reason"] = str(exc)
        finally:
            self.state["total_run_seconds"] += time.monotonic() - self.started
            self.seal()
            self.save()
            self.journal.close()
            print((self.directory / "progress.json").read_text(), flush=True)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--mode", choices=["high", "odd", "five", "seventeen", "fermat257"], required=True)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--seed-modulus", type=int, default=2**21)
    parser.add_argument("--max-new-nodes", type=int, default=20000)
    parser.add_argument("--max-seconds", type=float, default=90)
    parser.add_argument("--chunk-nodes", type=int, default=1000)
    parser.add_argument("--window-multiplier", type=int, default=16)
    parser.add_argument("--cutoff-mantissa-bits", type=int, default=8)
    parser.add_argument("--reserved-slot", action="store_true")
    parser.add_argument("--three-path-mod3", action="store_true")
    parser.add_argument("--zero-mod5", action="store_true")
    parser.add_argument("--mersenne-odd-tail", action="store_true")
    parser.add_argument("--mersenne-window", action="store_true")
    parser.add_argument("--terminal-packing", action="store_true")
    parser.add_argument("--reserved-singleton", action="store_true")
    parser.add_argument("--reserved-none", action="store_true")
    parser.add_argument("--residue-modulus", type=int, choices=[0, 15, 105, 165, 1155], default=0)
    args = parser.parse_args()
    if args.seed_modulus < 4:
        parser.error("seed modulus must be at least4")
    if args.window_multiplier < 4 or not 0 <= args.cutoff_mantissa_bits <= 16:
        parser.error("window multiplier must be at least4, mantissa bits0..16")
    signal.signal(signal.SIGTERM, stop_requested)
    signal.signal(signal.SIGINT, stop_requested)
    Driver(args).run()


if __name__ == "__main__":
    main()
