#!/usr/bin/env python3
"""Deterministically translate one frozen positive certificate to kernel Lean.

No mathematical claim is accepted from the JSON. Every coloring, triangle,
weighted inequality and pivot branch set is restated as a closed Lean goal.
Only one requested core is emitted; bulk generation requires a separate call.
"""
from __future__ import annotations

import argparse
import gzip
import hashlib
import json
from pathlib import Path


def lean_list(values):
    return "[" + ",".join(map(str, values)) + "]"


def pair_index(a, b):
    x, y = sorted((a, b))
    return y * (y - 1) // 2 + x


def triangle_list(core):
    return [(a, b, c) for a in range(9) for b in range(a + 1, 9)
            for c in range(b + 1, 9)
            if all(core >> pair_index(x, y) & 1 for x, y in [(a, b), (a, c), (b, c)])]


def words_in(node):
    if node[0] == "C":
        return {node[1]}
    if node[0] == "W":
        return {c for c, _ in node[3]}
    if node[0] == "P":
        return {node[1]}.union(*(words_in(child) for _, child in node[2]))
    raise ValueError("Unknown certificate constructor")


class Generator:
    def __init__(self, record, namespace):
        self.record = record
        self.core = record["core"]
        self.namespace = namespace
        self.lines = []
        self.serial = 0
        self.pivoted = any(n[0] == "P" for n in record["colours"])

    def add(self, text=""):
        self.lines.extend(text.splitlines() or [""])

    def pool(self, word, previous, indent="  "):
        self.add(indent + "refine ⟨proper" + str(word) + ",?_⟩")
        self.add(indent + "intro s hs")
        if previous:
            self.add(indent + "simp only [List.mem_cons,List.not_mem_nil,or_false] at hs")
            if len(previous) == 1:
                self.add(indent + "rcases hs with rfl")
                self.add(indent + "decide")
            else:
                self.add(indent + "rcases hs with " + " | ".join("rfl" for _ in previous) + " <;> decide")
        else:
            self.add(indent + "exact False.elim (List.not_mem_nil hs)")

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
        self.add("private theorem " + name + " : Task " + str(self.core) + " triangles " +
                 lean_list(previous) + " " + str(budget) + " " + str(count) + " := by")
        if kind == "C" and count == 0:
            self.add("  apply zero_count " + str(node[1]))
            self.pool(node[1], previous)
        elif kind == "C":
            word = node[1]
            self.add("  refine constant_leaf " + str(word) + " ?_ ?_")
            self.add("  ·")
            self.pool(word, previous, "    ")
            self.add("  · have rows : ∀ s : Mask, fastLegal triangles s = true → 4 ≤ cost s →")
            self.add(f"        cost s + 4*({count}-1) ≤ {budget} → blocks s {word} = false := by decide")
            self.add("    intro s floor bound")
            self.add("    exact rows s.val s.property floor bound")
        elif kind == "W":
            alpha, beta, colors = node[1:]
            color_text = lean_list("(" + str(c) + "," + str(w) + ")" for c, w in colors)
            beta_text = "(" + str(beta) + ")" if beta < 0 else str(beta)
            self.add(f"  refine weighted_leaf {color_text} ?_ {alpha} {beta_text} (by decide) ?_ (by decide)")
            self.add("  · intro p hp")
            self.add("    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp")
            self.add("    rcases hp with " + " | ".join("rfl" for _ in colors))
            for word, _ in colors:
                self.add("    ·")
                self.pool(word, previous, "      ")
            self.add("  · have rows : ∀ s : Mask, fastLegal triangles s = true → 4 ≤ cost s →")
            self.add(f"        cost s + 4*({count}-1) ≤ {budget} →")
            self.add(f"        (charge blocks s {color_text} : Int) ≤ {alpha} * (cost s : Int) + {beta_text} := by decide")
            self.add("    intro s floor bound")
            self.add("    exact rows s.val s.property floor bound")
        elif kind == "P":
            word = node[1]
            self.add(f"  refine pivot {word} ?_ ?_")
            self.add("  ·")
            self.pool(word, previous, "    ")
            self.add("  · intro s hit floor bound")
            alternatives = " ∨ ".join("s.val = " + str(mask) for mask, _ in child_names) or "False"
            self.add("    have choices : ∀ s : Mask, fastLegal triangles s = true →")
            self.add(f"        blocks s {word} = true → 4 ≤ cost s → cost s + 4*{count-1} ≤ {budget} →")
            self.add("        " + alternatives + " := by decide")
            self.add("    have chosen := choices s.val s.property hit floor bound")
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
            raise ValueError("Unknown constructor or invalid zero case")
        self.add()
        return name

    def render(self):
        dependency = "NineMaskPivot" if self.pivoted else "NineMaskSemantics"
        self.add("module\nprelude\npublic import W868Draft." + dependency)
        self.add("\n@[expose] public section")
        self.add("set_option maxRecDepth 8192")
        self.add("set_option maxHeartbeats 4000000")
        self.add("namespace " + self.namespace)
        self.add("open W868.NineMasks W868.CoverSearch W868.PositiveCover\n")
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
        words = set().union(*(words_in(n) for n in self.record["colours"]))
        for word in sorted(words):
            self.add(f"private theorem proper{word} : Proper {self.core} {word} := by decide")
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
    record = None
    with gzip.open(args.certificate, "rt") as handle:
        for line in handle:
            row = json.loads(line)
            if row["core"] == args.core:
                if record is not None:
                    raise ValueError("Duplicated core")
                record = row
    if record is None:
        raise ValueError("Core not present in frozen source")
    text = Generator(record, args.namespace or f"W868.NineMasks.Core{args.core}").render()
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(text)
    print(json.dumps({"path": str(args.output), "source_sha256": hashlib.sha256(text.encode()).hexdigest(),
                      "core": args.core, "input_sha256": hashlib.sha256(args.certificate.read_bytes()).hexdigest()}))


if __name__ == "__main__":
    main()
