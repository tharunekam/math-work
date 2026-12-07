#!/usr/bin/env python3
"""Generate one positive core using proved bit-table price adapters.

The frozen certificate is unchanged. Every derived truth word, proper
coloring, triangle, integer price and branch cover is checked by Lean.
This is a separate candidate generator, not a replacement for the original
already checkpointed generator or an instruction to start a compiler.
"""
from __future__ import annotations

import argparse
from functools import lru_cache
import gzip
import hashlib
import json
from pathlib import Path

from nine_positive_lean import Generator as OriginalGenerator
from nine_positive_lean import lean_list, triangle_list, words_in


CERTIFICATE_SHA256 = "8cfeeee9ece3ead3c4d57131fb30313cbef23c13c1f624de5ca9f1b7dc589abf"
ORIGINAL_GENERATOR_SHA256 = "86ace79d43e4906c6e5aeb3b2e7546c788a07758c9902e70e090ff51f0314140"


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


@lru_cache(maxsize=None)
def blocker_word(color):
    return sum(1 << mask for mask in range(512)
               if {color >> (2 * v) & 3 for v in range(9) if mask >> v & 1} == {0, 1, 2, 3})


def legal_word(core):
    triangles = triangle_list(core)
    return sum(1 << mask for mask in range(512)
               if not any(all(mask >> v & 1 for v in t) for t in triangles))


def needed_blockers(node, count):
    if node[0] == "C":
        return {node[1]} if count else set()
    if node[0] == "W":
        return {color for color, _weight in node[3]}
    if node[0] == "P":
        return {node[1]}.union(*(needed_blockers(child, count - 1) for _mask, child in node[2]))
    raise ValueError("Unknown certificate constructor")


class Generator(OriginalGenerator):
    def __init__(self, record, namespace):
        super().__init__(record, namespace)
        self.gate = legal_word(self.core)

    def split_entries(self, name, entries, proof):
        self.add("    intro p hp")
        self.add("    simp only [" + name + ",List.mem_cons,List.not_mem_nil,or_false] at hp")
        self.add("    rcases hp with " + " | ".join("rfl" for _ in entries))
        for color, weight in entries:
            self.add("    ·")
            proof(color, weight)

    def emit(self, node, budget, count, previous):
        self.serial += 1
        name = "node" + str(self.serial)
        kind = node[0]
        child_names = []
        if kind == "P":
            if count == 0:
                raise ValueError("Pivot at zero attachment count")
            for mask, child in node[2]:
                child_names.append((mask, self.emit(child, budget - int(mask).bit_count(), count - 1,
                                                   [mask] + previous)))
        if kind == "W":
            entries_name = name + "Entries"
            entries = lean_list(f"({c},{w},{blocker_word(c)})" for c, w in node[3])
            self.add(f"private def {entries_name} : List WordLeaves.Entry := {entries}")
            self.add()
        self.add("private theorem " + name + " : Task " + str(self.core) + " triangles " +
                 lean_list(previous) + " " + str(budget) + " " + str(count) + " := by")
        if kind == "C" and count == 0:
            self.add("  apply zero_count " + str(node[1]))
            self.pool(node[1], previous)
        elif kind == "C":
            color = node[1]
            self.add(f"  refine WordLeaves.constant {color} {blocker_word(color)} {self.gate} ?_ "
                     f"blocker{color} gate_code ?_")
            self.add("  ·")
            self.pool(color, previous, "    ")
            self.add("  · decide")
        elif kind == "W":
            alpha, beta, entries = node[1:]
            beta_text = f"({beta})" if beta < 0 else str(beta)
            self.add(f"  refine WordLeaves.weighted {entries_name} {self.gate} ?_ ?_ gate_code "
                     f"{alpha} {beta_text} (by decide) ?_ (by decide)")
            self.add("  ·")
            self.split_entries(entries_name, entries,
                               lambda color, _weight: self.add("      exact blocker" + str(color)))
            self.add("  ·")
            self.split_entries(entries_name, entries,
                               lambda color, _weight: self.pool(color, previous, "      "))
            self.add("  · decide")
        elif kind == "P":
            color = node[1]
            self.add(f"  refine pivot {color} ?_ ?_")
            self.add("  ·")
            self.pool(color, previous, "    ")
            self.add("  · intro s hit floor bound")
            alternatives = " ∨ ".join("s.val = " + str(mask) for mask, _ in child_names) or "False"
            self.add(f"    have choices : ∀ s : Mask, ({self.gate} : Nat).testBit s.val = true →")
            self.add(f"        ({blocker_word(color)} : Nat).testBit s.val = true →")
            self.add(f"        4 ≤ fastCost s → fastCost s + 4*{count-1} ≤ {budget} →")
            self.add("        " + alternatives + " := by decide")
            self.add("    have allowed := legalWord_true s.val s.property")
            self.add("    rw [gate_code] at allowed")
            self.add(f"    have hitWord : ({blocker_word(color)} : Nat).testBit s.val.val = true := by")
            self.add(f"      rw [←blocker{color},blockWord_bit]")
            self.add("      exact hit")
            self.add("    have low : 4 ≤ fastCost s.val := by rw [fastCost_eq]; exact floor")
            self.add(f"    have high : fastCost s.val + 4*{count-1} ≤ {budget} := by")
            self.add("      rw [fastCost_eq]")
            self.add("      exact bound")
            self.add("    have chosen := choices s.val allowed hitWord low high")
            if child_names:
                self.add("    rcases chosen with " + " | ".join("h" for _ in child_names))
                for mask, child in child_names:
                    self.add(f"    · have eq : s.val = ({mask} : Mask) := Fin.ext h")
                    self.add("      change Task _ _ (s.val :: _) (_ - cost s.val) _")
                    self.add("      rw [eq]")
                    self.add("      exact " + child)
            else:
                self.add("    exact False.elim chosen")
        else:
            raise ValueError("Unknown certificate constructor")
        self.add()
        return name

    def render(self):
        self.add("module\nprelude\npublic import W868Draft.NineMaskWordLeaves")
        if self.pivoted:
            self.add("public import W868Draft.NineMaskPivot")
        self.add("\n@[expose] public section")
        self.add("set_option maxRecDepth 8192")
        self.add("set_option maxHeartbeats 4000000")
        self.add("set_option exponentiation.threshold 1024")
        self.add("namespace " + self.namespace)
        self.add("open W868.NineMasks W868.NineMasks.Words W868.CoverSearch W868.PositiveCover\n")
        triangles = triangle_list(self.core)
        triples = lean_list("(" + ",".join(map(str, t)) + ")" for t in triangles)
        self.add("private def triangles : List Triple := " + triples)
        self.add(f"private theorem triangles_valid : ∀ t ∈ triangles, Triangle {self.core} t := by")
        self.add("  intro t ht")
        self.add("  simp only [triangles,List.mem_cons,List.not_mem_nil,or_false] at ht")
        if triangles:
            if len(triangles) == 1:
                self.add("  rcases ht with rfl")
                self.add("  decide")
            else:
                self.add("  rcases ht with " + " | ".join("rfl" for _ in triangles) + " <;> decide")
        else:
            self.add("  exact False.elim ht")
        self.add()
        self.add(f"private theorem gate_code : legalWord triangles = {self.gate} := by decide")
        words = set().union(*(words_in(n) for n in self.record["colours"]))
        blockers = set().union(*(needed_blockers(node, m) for m, node in enumerate(self.record["colours"])))
        for color in sorted(words):
            self.add(f"private theorem proper{color} : Proper {self.core} {color} := by decide")
            if color in blockers:
                self.add(f"private theorem blocker{color} : blockWord {color} = {blocker_word(color)} := by decide")
        self.add()
        edges = self.core.bit_count()
        budget = 28 - edges
        if edges > 28 or len(self.record["colours"]) != budget // 4 + 1:
            raise ValueError("Incomplete or invalid count roots")
        roots = [self.emit(node, budget, m, []) for m, node in enumerate(self.record["colours"])]
        self.add(f"theorem checked : Result {self.core} (28-edgeCount {self.core}) := by")
        self.add(f"  have count : edgeCount {self.core} = {edges} := by decide")
        self.add("  rw [count]")
        self.add("  apply finish triangles triangles_valid")
        self.add("  intro m hm")
        self.add("  match m with")
        for m, root in enumerate(roots):
            self.add("  | " + str(m) + " => exact " + root)
        self.add("  | k+" + str(len(roots)) + " => omega")
        self.add("\nend " + self.namespace)
        self.add("\n#print axioms " + self.namespace + ".checked")
        return "\n".join(self.lines) + "\n"


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("certificate", type=Path)
    parser.add_argument("core", type=int)
    parser.add_argument("output", type=Path)
    parser.add_argument("--namespace")
    args = parser.parse_args()
    if digest(args.certificate) != CERTIFICATE_SHA256:
        raise ValueError("The frozen positive certificate changed")
    original = Path(__file__).with_name("nine_positive_lean.py")
    if digest(original) != ORIGINAL_GENERATOR_SHA256:
        raise ValueError("The inherited original source-format and pool helpers changed")
    selected = []
    with gzip.open(args.certificate, "rt") as handle:
        for line in handle:
            row = json.loads(line)
            if row["core"] == args.core:
                selected.append(row)
    if len(selected) != 1:
        raise ValueError("Expected exactly one selected core in the frozen certificate")
    namespace = args.namespace or f"W868.NineMasks.WordCore{args.core}"
    text = Generator(selected[0], namespace).render()
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(text)
    manifest = {
        "source": str(args.output), "source_sha256": digest(args.output), "core": args.core,
        "certificate_sha256": CERTIFICATE_SHA256, "generator_sha256": digest(Path(__file__)),
        "original_helper_sha256": ORIGINAL_GENERATOR_SHA256,
        "expected_declarations": [namespace + ".checked"],
        "verification": "Pending; this generator does not launch Lean",
    }
    args.output.with_suffix(".sources.json").write_text(json.dumps(manifest, indent=2) + "\n")
    print(json.dumps(manifest))


if __name__ == "__main__":
    main()
