#!/usr/bin/env python3
"""Exact ordered-cell forest exporter for MathFleetLinearCover.

Input is the root/solver JSON result (optionally gzip compressed). Every
17-dimensional dual is replayed before eliminating epsilon. Output retains
the original scope, adds explicitly named weak frontier-closure cells, and
never labels a partial forest as a sparse-half proof.

All large integer values in the normalized JSON are decimal strings.
The generated Lean has a conditional tree-validity interface by default;
--emit-validity additionally emits the finite kernel check.
"""
import argparse
from collections import Counter
from fractions import Fraction as F
import functools
import gzip
import hashlib
import json
import math
import sys

SCHEMA = "MathFleetLinearCover.projected.v1"

def as_row(row, n, eps=0, sign=1):
    a = tuple(F(x) * sign for x in row["coefficients"])
    if len(a) == n:
        a = a + (F(eps),)
    if len(a) != n + 1:
        raise ValueError(("row dimension", len(a), n + 1))
    return a, F(row["bound"]) * sign

def canonical_form(a, b, n):
    # Inequality a.w <= b is the nonnegative affine form b - a.w.
    xs = (F(b),) + tuple(-F(x) for x in a[:n])
    den = math.lcm(*(x.denominator for x in xs))
    ints = tuple(int(x * den) for x in xs)
    div = functools.reduce(math.gcd, (abs(x) for x in ints), 0) or 1
    return tuple(x // div for x in ints), F(den, div)

class Exporter:
    def __init__(self, data, namespace="ProjectedForest", dimension=16,
                 upper="1/5", epsilon_upper="1/20", emit_validity=False):
        self.data = data
        self.n = dimension
        self.namespace = namespace
        self.upper = F(upper)
        self.epsilon_upper = F(epsilon_upper)
        self.emit_validity = emit_validity
        self.forms, self.interned = [], {}
        self.metrics = Counter()
        self.original_base_support = Counter()
        self.actual_base_support = Counter()
        self.multiplier_bits, self.terms_per_leaf = [], []
        self.leaf_records, self.frontier_records = [], []
        self.used_cells = set()
        self.nodes = {}
        for node in data["tree"]:
            p = self.path_key(node["path"])
            if p in self.nodes:
                raise ValueError(("duplicate node path", p))
            self.nodes[p] = node
        self.declared_frontier = {}
        by_id = {int(node["id"]): node for node in data["tree"]}
        for tag in ("pending", "unresolved"):
            for original_entry in data.get(tag, []):
                entry = original_entry
                if isinstance(entry, int):
                    if entry not in by_id:
                        raise ValueError(("unknown unresolved node ID", entry))
                    node = by_id[entry]
                    entry = {"path": node["path"], "parent": node.get("parent"),
                             "node_id": entry, "original_entry": original_entry}
                if not isinstance(entry, dict) or "path" not in entry:
                    raise ValueError(("frontier entry without path", tag, entry))
                p = self.path_key(entry["path"])
                if p in self.declared_frontier:
                    raise ValueError(("duplicate frontier path", p))
                self.declared_frontier[p] = (tag, entry)
        self.visited, self.visited_frontier = set(), set()
        self.base_meta = []
        for row in data["base"]:
            a, b = as_row(row, self.n)
            if a[-1] < 0:
                raise ValueError(("negative epsilon coefficient in base", row))
            self.base_meta.append(self.meta(a, b, strict=a[-1] > 0))
        self.bounds_meta = []
        for i in range(self.n + 1):
            a = [F(0)] * (self.n + 1)
            a[i] = 1
            b = self.epsilon_upper if i == self.n else self.upper
            self.bounds_meta.append(self.meta(tuple(a), b, strict=False,
                                              dropped=i == self.n))
            a = [F(0)] * (self.n + 1)
            a[i] = -1
            self.bounds_meta.append(self.meta(tuple(a), F(0), strict=False,
                                              dropped=i == self.n))
        self.eq_meta = []
        for row in data["equalities"]:
            a, b = as_row(row, self.n)
            if a[-1] != 0:
                raise ValueError("epsilon-dependent equality")
            self.eq_meta.append(self.meta(a, b, strict=False))
        self.cell_meta, self.cell_atoms = [], []
        for cell in data["cells"]:
            cm = []
            for row in cell["rows"]:
                a, b = as_row(row, self.n)
                if a[-1] != 0:
                    raise ValueError("epsilon-dependent cell guard")
                cm.append(self.meta(a, b, strict=False))
            if not cm:
                raise ValueError("empty cell: must be handled explicitly")
            self.cell_meta.append(cm)
            self.cell_atoms.append([x["atom"] for x in cm])
        self.source_cell_count = len(self.cell_atoms)
        # Context entries: (atom, strict, original base index or None).
        self.base = [(x["atom"], x["strict"], i)
                     for i, x in enumerate(self.base_meta)]
        self.base += [(x["atom"], False, None)
                      for x in self.bounds_meta[:2*self.n]]
        for x in self.eq_meta:
            self.base.append((x["atom"], False, None))
            self.base.append((self.negate(x["atom"]), False, None))

    @staticmethod
    def path_key(path):
        return tuple((int(c), int(k)) for c, k in path)

    @staticmethod
    def negate(atom):
        return atom[0], not atom[1]

    def intern(self, form):
        if form in self.interned:
            return self.interned[form], False
        neg = tuple(-x for x in form)
        if neg in self.interned:
            return self.interned[neg], True
        i = len(self.forms)
        self.forms.append(form)
        self.interned[form] = i
        return i, False

    def meta(self, a, b, strict=False, dropped=False):
        form, factor = canonical_form(a, b, self.n)
        # Pure auxiliary epsilon bounds have zero real slopes; they are
        # removed rather than added as assumptions of the projected proof.
        atom = None if dropped else self.intern(form)
        return {"a": tuple(a), "b": F(b), "factor": factor,
                "atom": atom, "strict": bool(strict), "dropped": dropped}

    def negated_guard(self, meta):
        a = tuple(-x for x in meta["a"][:self.n]) + (F(1),)
        return self.meta(a, -meta["b"], strict=True)

    def path_meta(self, path):
        result = []
        for ci, k in path:
            if not 0 <= ci < len(self.cell_meta):
                raise ValueError(("cell index", ci))
            cell = self.cell_meta[ci]
            if not 0 <= k < len(cell):
                raise ValueError(("guard index", ci, k))
            result.extend(cell[:k])
            result.append(self.negated_guard(cell[k]))
        return result

    def context_index(self, ctx, atom, require_strict=False):
        matches = [i for i, (a, strict, origin) in enumerate(ctx)
                   if a == atom and (strict or not require_strict)]
        if not matches:
            raise ValueError(("missing context literal", atom, require_strict))
        if not require_strict:
            weak = [i for i in matches if not ctx[i][1]]
            if weak:
                return weak[0]
        return matches[0]

    def atom_form(self, atom):
        f = self.forms[atom[0]]
        return tuple(-x for x in f) if atom[1] else f

    def leaf(self, node, ctx):
        cert = node["certificate"]
        selected = self.base_meta + self.path_meta(node["path"])
        allrows = selected + self.bounds_meta
        total_a, total_b = [F(0)] * (self.n + 1), F(0)
        coeff = {}
        dropped_upper, dropped_lower = F(0), F(0)

        def accumulate(meta, value, equality=False):
            nonlocal total_b, dropped_upper, dropped_lower
            if value == 0:
                return
            if not equality and value < 0:
                raise ValueError(("negative inequality multiplier", node["id"]))
            for j, a in enumerate(meta["a"]):
                total_a[j] += value * a
            total_b += value * meta["b"]
            if meta["dropped"]:
                if meta["a"][-1] > 0:
                    dropped_upper += value
                else:
                    dropped_lower += value
                return
            atom = meta["atom"]
            if value < 0:
                atom = self.negate(atom)
                value = -value
            ix = self.context_index(ctx, atom, meta["strict"])
            coeff[ix] = coeff.get(ix, F(0)) + value / meta["factor"]

        for i, value in cert["inequality_multipliers"]:
            i, value = int(i), F(value)
            if not 0 <= i < len(allrows):
                raise ValueError(("inequality index", node["id"], i, len(allrows)))
            if i < len(self.base_meta) and value:
                self.original_base_support[i] += 1
            accumulate(allrows[i], value)
        for i, value in cert["equality_multipliers"]:
            i = int(i)
            if not 0 <= i < len(self.eq_meta):
                raise ValueError(("equality index", node["id"], i))
            accumulate(self.eq_meta[i], F(value), equality=True)

        declared_a = tuple(F(x) for x in cert["result_coefficients"])
        declared_b = F(cert["result_bound"])
        if tuple(total_a) != declared_a or total_b != declared_b:
            raise ValueError(("original 17D replay failed", node["id"],
                              [str(x) for x in total_a], str(total_b)))
        if any(total_a[:self.n]):
            raise ValueError(("nonzero projected dual slopes", node["id"]))
        kind = cert["kind"]
        if kind == "closure_contradiction":
            if total_a[-1] != 0 or total_b >= 0:
                raise ValueError(("invalid closure result", node["id"]))
        elif kind == "strict_margin_nonpositive":
            if total_a[-1] <= 0 or total_b > 0:
                raise ValueError(("invalid strict-margin result", node["id"]))
        else:
            raise ValueError(("unknown certificate kind", kind))
        projected_bound = total_b - dropped_upper * self.epsilon_upper
        if projected_bound > 0:
            raise ValueError(("positive projected bound", node["id"]))

        den = math.lcm(*(v.denominator for v in coeff.values()))
        terms = [(i, int(v*den)) for i, v in sorted(coeff.items()) if v]
        divisor = functools.reduce(math.gcd, (k for i, k in terms), 0) or 1
        terms = [(i, k//divisor) for i, k in terms]
        if not terms:
            raise ValueError(("empty projected refutation", node["id"]))
        isum = [0] * (self.n + 1)
        for i, k in terms:
            if k <= 0:
                raise ValueError("nonpositive exported term")
            f = self.atom_form(ctx[i][0])
            isum = [x + k*y for x, y in zip(isum, f)]
            if ctx[i][2] is not None:
                self.actual_base_support[ctx[i][2]] += 1
        expected_constant = projected_bound * F(den, divisor)
        if any(isum[1:]) or F(isum[0]) != expected_constant:
            raise ValueError(("projected integer replay failed", node["id"]))
        witness = next((j for j, (i, k) in enumerate(terms) if ctx[i][1] and k > 0), 0)
        if isum[0] > 0 or (isum[0] == 0 and not ctx[terms[witness][0]][1]):
            raise ValueError(("no strict witness at zero constant", node["id"]))
        self.metrics["refutations"] += 1
        self.metrics["source_" + kind] += 1
        self.metrics["negative_constant" if isum[0] < 0 else "strict_zero_constant"] += 1
        self.metrics["terms"] += len(terms)
        self.terms_per_leaf.append(len(terms))
        self.multiplier_bits.extend(k.bit_length() for i, k in terms)
        record = {
            "node": int(node["id"]), "context_length": len(ctx),
            "terms": [[i, str(k)] for i, k in terms],
            "strictWitness": witness, "constant": str(isum[0]),
            "source_kind": kind, "projected_bound": str(projected_bound),
            "dropped_epsilon_upper_multiplier": str(dropped_upper),
            "dropped_epsilon_lower_multiplier": str(dropped_lower),
            "support": [
                {"atom": list(ctx[i][0]), "strict": ctx[i][1],
                 "multiplier": str(k), "base_origin": ctx[i][2]}
                for i, k in terms],
        }
        self.leaf_records.append(record)
        return ("contradiction", terms, witness)

    def identity_leaf(self, index, guards, ctx):
        self.metrics["covered_leaves"] += 1
        certs = []
        for atom in guards:
            ix = self.context_index(ctx, atom)
            # Exact coefficient/constant equality follows from identity.
            if self.atom_form(ctx[ix][0]) != self.atom_form(atom):
                raise ValueError("identity guard mismatch")
            certs.append((1, [(ix, 1)]))
        return ("leaf", index, certs)

    def frontier(self, path, ctx, tag, entry):
        self.visited_frontier.add(path)
        lits = self.path_meta(path)
        guards = []
        seen = set()
        for meta in lits:
            if meta["atom"] not in seen:
                guards.append(meta["atom"])
                seen.add(meta["atom"])
        index = len(self.cell_atoms)
        self.cell_atoms.append(guards)
        self.frontier_records.append({
            "cell_index": index, "kind": tag,
            "path": [list(x) for x in path], "parent": entry.get("parent"),
            "exact_path_literals": [
                {"atom": list(x["atom"]), "strict": x["strict"]} for x in lits],
            "weak_closure_guards": [list(x) for x in guards],
            "sparse_half_claimed": False,
        })
        self.metrics["frontier_leaves"] += 1
        return self.identity_leaf(index, guards, ctx)

    def build(self, path, ctx):
        if path in self.visited:
            raise ValueError(("tree revisit", path))
        self.visited.add(path)
        node = self.nodes.get(path)
        frontier = self.declared_frontier.get(path)
        if node is None:
            if frontier is None:
                raise ValueError(("missing node without declared frontier", path))
            return self.frontier(path, ctx, *frontier)
        if frontier is not None and node["kind"] in ("cell_split", "exact_closed"):
            raise ValueError(("closed/split node also pending", path))
        if node["kind"] == "exact_closed":
            return self.leaf(node, ctx)
        if node["kind"] != "cell_split":
            if frontier is None:
                raise ValueError(("unrecognized node without frontier", node["kind"], path))
            return self.frontier(path, ctx, *frontier)
        ci = int(node["cell"])
        self.used_cells.add(ci)
        guards = self.cell_atoms[ci]
        def branches(k, current):
            if k == len(guards):
                return self.identity_leaf(ci, guards, current)
            atom = guards[k]
            left = branches(k+1, [(atom, False, None)] + current)
            right = self.build(path + ((ci, k),),
                               [(self.negate(atom), True, None)] + current)
            self.metrics["binary_splits"] += 1
            return ("split", atom, left, right)
        return branches(0, ctx)

    @staticmethod
    def atom_lean(a):
        return "⟨" + str(a[0]) + "," + str(a[1]).lower() + "⟩"

    @staticmethod
    def terms_lean(terms):
        return "[" + ",".join("(" + str(i) + "," + str(k) + ")" for i, k in terms) + "]"

    def tree_lean(self, tree):
        kind = tree[0]
        if kind == "contradiction":
            return "(.contradiction ⟨" + self.terms_lean(tree[1]) + "," + str(tree[2]) + "⟩)"
        if kind == "leaf":
            cs = ["⟨" + str(s) + "," + self.terms_lean(ts) + "⟩" for s, ts in tree[2]]
            return "(.leaf " + str(tree[1]) + " [" + ",".join(cs) + "])"
        return "(.split " + self.atom_lean(tree[1]) + " " + self.tree_lean(tree[2]) + " " + self.tree_lean(tree[3]) + ")"

    def lean(self, tree):
        r, m, n = len(self.forms), len(self.cell_atoms), self.n
        vec = lambda xs: "![" + ",".join(xs) + "]"
        form = lambda f: "⟨" + str(f[0]) + "," + vec(map(str, f[1:])) + "⟩"
        base = "[" + ",".join("⟨" + self.atom_lean(a) + "," + str(st).lower() + "⟩"
                              for a, st, origin in self.base) + "]"
        cells = vec("[" + ",".join(map(self.atom_lean, c)) + "]" for c in self.cell_atoms)
        header = (
            "/- Exact projected forest. Frontier cells are weak closures of unfinished\n"
            "paths and have NO sparse-half endpoint. This file makes no completion claim. -/\n"
            "namespace MathFleetLinearCover." + self.namespace + "\n"
            "open MathFleetLinearCover\n")
        source = header
        source += "def rows : Fin " + str(r) + " → Form " + str(n) + " := " + vec(map(form, self.forms)) + "\n"
        source += "def base : List (Lit " + str(r) + ") := " + base + "\n"
        source += "def solvedCellCount : ℕ := " + str(self.source_cell_count) + "\n"
        source += "def cells : Fin " + str(m) + " → List (Atom " + str(r) + ") := " + cells + "\n"
        source += "def tree : Tree " + str(m) + " " + str(r) + " := " + self.tree_lean(tree) + "\n"
        if self.emit_validity:
            source += "set_option maxRecDepth 100000 in\nset_option maxHeartbeats 64000000 in\n"
            source += "theorem tree_valid : ValidTree rows cells base tree := by decide\n"
        source += "theorem solved_or_frontier_of_valid\n"
        source += "    (hv : ValidTree rows cells base tree) (w : Fin " + str(n) + " → ℝ)\n"
        source += "    (hb : Satisfied rows base w) :\n"
        source += "    ∃ i : Fin " + str(m) + ", ∀ g ∈ cells i, 0 ≤ evalAtom rows g w :=\n"
        source += "  tree_sound rows cells tree w base hv hb\n"
        if self.emit_validity:
            source += "theorem solved_or_frontier (w : Fin " + str(n) + " → ℝ)\n"
            source += "    (hb : Satisfied rows base w) :\n"
            source += "    ∃ i : Fin " + str(m) + ", ∀ g ∈ cells i, 0 ≤ evalAtom rows g w :=\n"
            source += "  solved_or_frontier_of_valid tree_valid w hb\n"
        source += "end MathFleetLinearCover." + self.namespace + "\n"
        return source

    def run(self):
        tree = self.build((), self.base)
        missing_nodes = set(self.nodes) - self.visited
        missing_frontier = set(self.declared_frontier) - self.visited_frontier
        if missing_nodes or missing_frontier:
            raise ValueError(("unreachable records", len(missing_nodes), len(missing_frontier)))
        if self.metrics["refutations"] != sum(x["kind"] == "exact_closed" for x in self.nodes.values()):
            raise ValueError("refutation count mismatch")
        source = self.lean(tree)
        intbits = [abs(x).bit_length() for f in self.forms for x in f]
        def qtile(xs, num, den):
            return sorted(xs)[(len(xs)-1)*num//den] if xs else 0
        report = {
            "schema": SCHEMA, "status": "EXACT_PROJECTED_REPLAY_PASS",
            "target_verified": False, "scope": self.data["scope"],
            "source_tree_nodes": len(self.nodes),
            "source_registered_cells": self.source_cell_count,
            "source_used_cells": len(self.used_cells),
            "normalized_rows": len(self.forms), "base_literals": len(self.base),
            "frontier_cells": len(self.frontier_records),
            "metrics": dict(self.metrics),
            "max_terms_per_refutation": max(self.terms_per_leaf, default=0),
            "median_terms_per_refutation": qtile(self.terms_per_leaf, 1, 2),
            "max_multiplier_bits": max(self.multiplier_bits, default=0),
            "median_multiplier_bits": qtile(self.multiplier_bits, 1, 2),
            "p95_multiplier_bits": qtile(self.multiplier_bits, 95, 100),
            "max_row_integer_bits": max(intbits, default=0),
            "lean_bytes": len(source.encode()),
            "lean_sha256": hashlib.sha256(source.encode()).hexdigest(),
            "kernel_tree_validity_emitted": self.emit_validity,
            "kernel_checked": False,
            "base_support": [
                {"index": i, "origin": row.get("origin"),
                 "strict": self.base_meta[i]["strict"],
                 "source_dual_leaf_usage": self.original_base_support[i],
                 "exported_context_term_usage": self.actual_base_support[i]}
                for i, row in enumerate(self.data["base"])],
            "frontier_scope": "Known solved cells OR weak closures of declared pending/unresolved paths.",
        }
        # Arrays avoid repetitive JSON keys in the main AST; large integers
        # are decimal strings, so a JavaScript consumer cannot round them.
        def json_tree(t):
            if t[0] == "contradiction":
                return ["contradiction", [[i, str(k)] for i, k in t[1]], t[2]]
            if t[0] == "leaf":
                return ["leaf", t[1], [[s, [[i, str(k)] for i, k in ts]] for s, ts in t[2]]]
            return ["split", list(t[1]), json_tree(t[2]), json_tree(t[3])]
        normalized = {
            "schema": SCHEMA, "target_verified": False, "scope": self.data["scope"],
            "dimension": self.n, "row_format": ["constant", "coefficients"],
            "rows": [[str(f[0]), [str(x) for x in f[1:]]] for f in self.forms],
            "base": [[list(a), st] for a, st, origin in self.base],
            "solved_cell_count": self.source_cell_count,
            "source_cell_metadata": [{k:v for k,v in c.items() if k != "rows"} for c in self.data["cells"]],
            "cells": [[list(a) for a in c] for c in self.cell_atoms],
            "tree": json_tree(tree), "frontiers": self.frontier_records,
            "refutations": self.leaf_records, "report": report,
        }
        return normalized, source, report

def export(data, **kwargs):
    sys.setrecursionlimit(max(100000, sys.getrecursionlimit()))
    return Exporter(data, **kwargs).run()

def extract_subtree(data, node_id):
    """Rebase a named source subtree without changing the dual row layout.

    Original prefix rows become extra base premises, in their original order.
    Child paths lose that prefix. Source-cell indices are remapped without
    changing a single row or multiplier. Thus every original dual index still
    addresses exactly the same 17-dimensional row.
    """
    by_id = {int(node["id"]): node for node in data["tree"]}
    if node_id not in by_id:
        raise ValueError(("unknown subtree root", node_id))
    root = by_id[node_id]
    prefix = Exporter.path_key(root["path"])
    def under(path):
        return tuple(path[:len(prefix)]) == prefix
    nodes = [dict(x) for x in data["tree"]
             if under(Exporter.path_key(x["path"]))]
    frontier = {"pending": [], "unresolved": []}
    for kind in frontier:
        for original in data.get(kind, []):
            x = original
            if isinstance(x, int):
                if x not in by_id:
                    raise ValueError(("unknown frontier ID", x))
                node = by_id[x]
                x = {"path":node["path"], "parent":node.get("parent"),
                     "node_id":original, "original_entry":original}
            if not isinstance(x, dict) or "path" not in x:
                raise ValueError(("frontier lacks path", x))
            if under(Exporter.path_key(x["path"])):
                frontier[kind].append(dict(x))
    n = len(data["base"][0]["coefficients"]) - 1
    extra = []
    for ci, k in prefix:
        for j in range(k):
            a, b = as_row(data["cells"][ci]["rows"][j], n)
            extra.append({"coefficients":list(map(str,a)), "bound":str(b),
                          "origin":"subtree_prefix:"+str(ci)+":"+str(j)+":weak"})
        a, b = as_row(data["cells"][ci]["rows"][k], n, eps=1, sign=-1)
        extra.append({"coefficients":list(map(str,a)), "bound":str(b),
                      "origin":"subtree_prefix:"+str(ci)+":"+str(k)+":strict"})
    for x in nodes:
        x["path"] = list(map(list, Exporter.path_key(x["path"])[len(prefix):]))
        if x["id"] == node_id:
            x["parent"] = None
    for entries in frontier.values():
        for x in entries:
            x["path"] = list(map(list, Exporter.path_key(x["path"])[len(prefix):]))
    used = set()
    for x in nodes:
        if x["kind"] == "cell_split":
            used.add(int(x["cell"]))
        used.update(ci for ci,k in x["path"])
    for entries in frontier.values():
        for x in entries:
            used.update(ci for ci,k in x["path"])
    used = sorted(used)
    remap = {old:new for new,old in enumerate(used)}
    for x in nodes:
        if x["kind"] == "cell_split":
            x["cell"] = remap[x["cell"]]
        x["path"] = [[remap[ci], k] for ci,k in x["path"]]
    for entries in frontier.values():
        for x in entries:
            x["path"] = [[remap[ci], k] for ci,k in x["path"]]
    cells = []
    for old in used:
        cell = dict(data["cells"][old])
        cell["original_registry_index"] = old
        cells.append(cell)
    return {
        "target_verified":False,
        "scope":"Explicit subtree rooted at original node "+str(node_id)+
                "; its exact prefix premises have been added to the base. Original scope: "+
                data["scope"],
        "source_subtree_root":node_id, "source_prefix":list(map(list,prefix)),
        "base":list(data["base"])+extra, "equalities":data["equalities"],
        "cells":cells, "tree":nodes, "pending":frontier["pending"],
        "unresolved":frontier["unresolved"],
        "terminal":"extracted_subtree", "closed":sum(x["kind"]=="exact_closed" for x in nodes),
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", nargs="?", default="-")
    parser.add_argument("--namespace", default="ProjectedForest")
    parser.add_argument("--lean")
    parser.add_argument("--normalized")
    parser.add_argument("--report")
    parser.add_argument("--emit-validity", action="store_true")
    parser.add_argument("--root-node", type=int)
    args = parser.parse_args()
    raw = sys.stdin.buffer.read() if args.input == "-" else open(args.input, "rb").read()
    if raw[:2] == b"\x1f\x8b":
        raw = gzip.decompress(raw)
    data = json.loads(raw)
    if args.root_node is not None:
        data = extract_subtree(data, args.root_node)
    norm, lean, report = export(data, namespace=args.namespace, emit_validity=args.emit_validity)
    if args.lean:
        with open(args.lean, "w") as out: out.write(lean)
    if args.normalized:
        payload = json.dumps(norm, separators=(",", ":"), ensure_ascii=False).encode()
        if args.normalized.endswith(".gz"): payload = gzip.compress(payload, mtime=0)
        with open(args.normalized, "wb") as out: out.write(payload)
    if args.report:
        with open(args.report, "w") as out: json.dump(report, out, indent=2)
    print(json.dumps(report, separators=(",", ":"), ensure_ascii=False))

if __name__ == "__main__":
    main()
