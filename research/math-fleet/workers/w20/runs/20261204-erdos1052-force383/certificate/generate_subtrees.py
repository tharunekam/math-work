"""Emit ordinary Lean source for bounded subtree computations.

The generator cannot accept a theorem. Each numerical assertion it emits is
an explicit `decide +kernel` obligation. Semantic composition uses proved
ordinary Lean lemmas; no metaprogramming or native proof axiom is generated.
"""

from __future__ import annotations

import argparse
import base64
from collections import Counter
from functools import lru_cache
import gzip
import hashlib
import json
from math import prod
from pathlib import Path


HERE = Path(__file__).resolve().parent
MATH = HERE.parent / "mathematics"
HUGE = 2**200
TRIAL = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53,
         59, 61, 67, 71, 73, 79, 83, 89, 97, 157, 733, 233, 223, 13367,
         431, 2351, 6361, 179951]


@lru_cache(None)
def composite(n):
    assert n > 0
    return any(1 < d < n and n % d == 0 for d in TRIAL) or (
        n < 2**64 and pow(2, n, n) != 2 % n)


def divisors(tokens):
    if not tokens:
        return [1]
    rest = divisors(tokens[1:])
    return rest + [tokens[0] * d for d in rest]


def remove_cost(d, tokens):
    out = []
    for p in tokens:
        if p > 1 and d % p == 0:
            d //= p
        else:
            out.append(p)
    assert d == 1
    return tuple(out)


def read_compressed_packet(packet):
    """Prefer the durable raw gzip, with the local base64 wrapper as fallback."""
    text = str(packet)
    gzip_path = Path(text[:-7] if text.endswith(".base64") else text)
    base64_path = Path(str(gzip_path) + ".base64")
    if gzip_path.exists():
        return gzip_path, gzip.decompress(gzip_path.read_bytes())
    if base64_path.exists():
        return base64_path, gzip.decompress(base64.b64decode(base64_path.read_bytes()))
    raise FileNotFoundError(f"Neither {gzip_path} nor {base64_path} exists")


class Tree:
    def __init__(self, name, packet, initial):
        self.name = name
        self.packet, raw = read_compressed_packet(packet)
        self.sha256 = hashlib.sha256(raw).hexdigest()
        report = json.loads(raw)
        assert not report["open"]
        self.records = {tuple(r["path"]): r for r in report["records"]}
        assert len(self.records) == len(report["records"])
        self.states = {}
        self.ordered_children = {}
        self.reconstruct((), initial)
        assert len(self.states) == len(self.records)

    def reconstruct(self, path, state):
        tokens, v, N = state
        rec = self.records[path]
        assert Counter(tokens) == Counter({p: e for p, e in rec["budget"]})
        assert rec["N"] == N
        self.states[path] = state
        if rec["kind"] == "pruned":
            self.ordered_children[path] = []
            return
        D = prod(tokens)
        num = 9 * D * HUGE * (HUGE - 1)
        den = 2**v * (HUGE + 1)**2
        assert den < num
        U = ((2 * len(tokens) + 4) * den) // (num - den) + 2 * len(tokens) + 4
        assert U == rec["U"] and U + 1 < 2**60 and U < HUGE and N > 3
        choices = []
        for d in dict.fromkeys(divisors(tokens)):
            for a in range(1, 61):
                r = d * 2**a - 1
                if r > U:
                    break
                if r < N or composite(r) or not 2**(v + a) * d < 9 * D * r:
                    continue
                rest = remove_cost(d, tokens)
                assert d * prod(rest) == D and all(q in tokens for q in rest)
                assert a > 0 and d > 0 and v + a <= HUGE
                choices.append((r, ((r,) + rest, v + a, r + 1)))
        assert sorted(r for r, _ in choices) == rec["candidates"], (self.name, path)
        self.ordered_children[path] = [path + (r,) for r, _ in choices]
        for r, child in choices:
            self.reconstruct(path + (r,), child)

    @lru_cache(None)
    def size(self, path):
        return 1 + sum(self.size(q) for q in self.ordered_children[path])

    @lru_cache(None)
    def height(self, path):
        return 1 + max((self.height(q) for q in self.ordered_children[path]), default=0)

    def cut(self, mode, threshold):
        selected, frontier, split, postorder = [], [], [], []

        def visit(path):
            selected.append(path)
            empty = self.records[path]["kind"] == "no_candidates"
            small = self.size(path) <= threshold if mode == "budget" else len(path) >= threshold
            if not empty and (small or self.records[path]["kind"] == "pruned"):
                frontier.append(path)
            else:
                split.append(path)
                for q in self.ordered_children[path]:
                    visit(q)
            postorder.append(path)

        visit(())
        return selected, set(frontier), set(split), postorder


def state_literal(state):
    tokens, exponent, lower = state
    return f"⟨[{', '.join(map(str, tokens))}], {exponent}, {lower}⟩"


def emit(trees, mode, threshold):
    suffix = f"{mode.capitalize()}{threshold}"
    namespace = "FleetCertificate.Subtrees" + suffix
    lines = ["import Mathlib", "",
             "/- GENERATED, NOT YET LEAN CHECKED. Assemble after SubtreeComposition.",
             "   Every numeric assertion below is an ordinary kernel proof obligation.",
             "   No Python result is installed as a theorem or axiom. -/",
             "open W20CompositeOracle", "", f"namespace {namespace}", ""]
    details = []
    for tree in trees:
        selected, front, split, post = tree.cut(mode, threshold)
        tag = "n" if tree.name == "no383" else "w"
        ids = {p: tag + str(i) for i, p in enumerate(selected)}
        for p in selected:
            initial = "no383Initial" if tree.name == "no383" else "with281Initial"
            value = initial if not p else state_literal(tree.states[p])
            lines.append(f"private def s{ids[p]} : State := {value}")
        lines.append("")
        for p in post:
            ident = ids[p]
            if p in front:
                fuel = tree.height(p)
                lines += ["set_option maxRecDepth 100000 in", "set_option maxHeartbeats 0 in",
                          f"private theorem v{ident} : search isComposite {fuel} s{ident} = true := by",
                          "  decide +kernel", "",
                          f"private theorem c{ident} : ¬ Counterexample s{ident} :=",
                          f"  absent_of_search isComposite isComposite_sound s{ident} {fuel} v{ident}", ""]
            else:
                kids = tree.ordered_children[p]
                child_list = "[" + ", ".join("s" + ids[q] for q in kids) + "]"
                lines += ["set_option maxRecDepth 100000 in", "set_option maxHeartbeats 0 in",
                          f"private theorem v{ident} : children isComposite s{ident} = some {child_list} := by",
                          "  decide +kernel", "",
                          f"private theorem c{ident} : ¬ Counterexample s{ident} := by",
                          f"  apply branch_closed_of_children isComposite isComposite_sound s{ident} {child_list} v{ident}",
                          "  intro t ht"]
                if not kids:
                    lines += ["  simp at ht", ""]
                elif len(kids) == 1:
                    lines += ["  have eq : t = s" + ids[kids[0]] + " := by simpa using ht",
                              "  subst t", "  exact c" + ids[kids[0]], ""]
                else:
                    lines += ["  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht",
                              "  rcases ht with " + " | ".join("rfl" for _ in kids)]
                    lines += ["  · exact c" + ids[q] for q in kids]
                    lines.append("")
        initial = "no383Initial" if tree.name == "no383" else "with281Initial"
        lines += [f"theorem {tree.name}_initial_absent : ¬ Counterexample {initial} := c{ids[()]}", ""]
        details.append({"tree": tree.name, "packet": str(tree.packet.relative_to(HERE.parent)),
                        "packet_decompressed_sha256": tree.sha256, "frontier_count": len(front),
                        "checked_parent_count": len(split), "state_literals": len(selected),
                        "maximum_frontier_nodes": max(tree.size(p) for p in front),
                        "maximum_frontier_fuel": max(tree.height(p) for p in front),
                        "frontier_node_total": sum(tree.size(p) for p in front),
                        "frontier": [{"state": "s" + ids[p], "path": p,
                                      "nodes": tree.size(p), "fuel": tree.height(p)}
                                     for p in selected if p in front]})
    lines += [f"end {namespace}", ""]
    data = "\n".join(lines).encode()
    return data, {"status": "GENERATED_UNVERIFIED_LEAN_SOURCE", "mode": mode,
                  "threshold": threshold, "namespace": namespace,
                  "source_bytes": len(data), "source_sha256": hashlib.sha256(data).hexdigest(),
                  "frontier_count": sum(x["frontier_count"] for x in details),
                  "checked_parent_count": sum(x["checked_parent_count"] for x in details),
                  "trees": details}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--output", type=Path, default=HERE / "subtrees")
    parser.add_argument("--max-source-bytes", type=int, default=350 * 1024)
    args = parser.parse_args()
    args.output.mkdir(exist_ok=True)
    trees = [Tree("no383", MATH / "search_no383_v2.result.json.gz",
                  ((3, 3, 3, 3, 31, 47, 127), 27, 414)),
             Tree("with281", MATH / "search281_cert_v2.result.json.gz",
                  ((3, 3, 3, 31, 127, 281), 28, 681))]
    summary = []
    for mode, threshold in [("budget", 512), ("budget", 1024), ("budget", 1536),
                            ("budget", 2048), ("depth", 3), ("depth", 4)]:
        data, manifest = emit(trees, mode, threshold)
        stem = "Subtrees" + mode.capitalize() + str(threshold)
        accepted_size = len(data) <= args.max_source_bytes
        if accepted_size:
            (args.output / (stem + ".lean")).write_bytes(data)
            (args.output / (stem + ".manifest.json")).write_text(json.dumps(manifest, indent=2) + "\n")
        summary.append({k: v for k, v in manifest.items() if k != "trees"} |
                       {"file_written": accepted_size, "source_file": stem + ".lean"})
    (args.output / "variants.json").write_text(json.dumps(summary, indent=2) + "\n")
    print(json.dumps(summary))


if __name__ == "__main__":
    main()
