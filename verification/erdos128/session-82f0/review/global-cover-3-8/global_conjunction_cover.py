"""Bounded exact-literal global cover optimization of the compressed 3/8 q tree.

Session82f0. Original proof/framework: W9061604 and attributed contributors.
Only exact equal or opposite (normal, threshold) rows share a Boolean atom.
No rescaling, mass-complement identity, graph symmetry, or new assumption is
used. Products and nonzero capacity duals determine the required literals;
squares are unconditional. Every candidate needs the unchanged q checkers.
"""
from pathlib import Path
from fractions import Fraction as F
from collections import defaultdict
import hashlib
import json
import time

HERE = Path(__file__).resolve().parent
OWNED = HERE.parents[1]
INPUT = OWNED / "compression/alpha-3-8-sos-common-grid.json"
INPUT_SHA = "977f46ed716f665459aeb2e9f92d0bbd3fb72d6d2f933bd9067c45155be58e80"
BASE_NORMALS, BASE_DUAL = 34, 22
LEAF_LIMIT, STATE_LIMIT, SECONDS_PER_MODE = 134, 12000, 15


def sha(b):
    return hashlib.sha256(b).hexdigest()


def canonical_row(a, b):
    a, b = tuple(a), F(b)
    assert len(a) == 13 and all(type(x) is int for x in a)
    first = next((x for x in a if x), b)
    sign = 1 if first >= 0 else -1
    return (tuple(sign*x for x in a), sign*b), sign


class Budget(Exception):
    pass


def main():
    raw = INPUT.read_bytes()
    assert sha(raw) == INPUT_SHA
    packet = json.loads(raw)
    assert packet["alpha"] == "3/8" and packet["orientation"] == []
    atoms, atom_ids, leaves = [], {}, []

    def literal(a, b):
        row, sign = canonical_row(a, b)
        if row not in atom_ids:
            atom_ids[row] = len(atoms)
            atoms.append(row)
        return sign*(atom_ids[row]+1)

    def extract(node, path):
        if node[0] == "b":
            _, a, b, left, right = node
            lit = literal(a, b)
            extract(left, path+[lit])
            extract(right, path+[-lit])
            return
        assert node[0] == "q"
        products, halves, squares = node[1]
        used = {i-BASE_NORMALS for a, b, q in products if F(q)>0
                for i in (a, b) if i >= BASE_NORMALS}
        used |= {i-BASE_DUAL for m, p, q, lo, hi in halves if F(q)>0
                 for i, v in lo+hi if i >= BASE_DUAL and F(v)}
        assert all(0 <= i < len(path) for i in used)
        req = frozenset(path[i] for i in used)
        leaves.append({"tree": node, "path": path, "used_path_indices": sorted(used),
                       "required": req, "bytes": len(json.dumps(node, separators=(",", ":")))})

    extract(packet["tree"], [])
    assert len(leaves) == 134
    clauses = []
    contradictory = []
    for i, leaf in enumerate(leaves):
        req = leaf["required"]
        if any(-x in req for x in req):
            contradictory.append(i)
            continue
        pos = sum(1 << (x-1) for x in req if x > 0)
        neg = sum(1 << (-x-1) for x in req if x < 0)
        clauses.append((pos, neg, i))

    def simplify(state):
        unique = {}
        for p, n, i in state:
            k = (p, n)
            if k not in unique or (leaves[i]["bytes"], i) < (leaves[unique[k]]["bytes"], unique[k]):
                unique[k] = i
        ordered = sorted(((p, n, i) for (p, n), i in unique.items()),
                         key=lambda x: ((x[0]|x[1]).bit_count(), leaves[x[2]]["bytes"], x[2]))
        out = []
        for p, n, i in ordered:
            if any((a & p) == a and (b & n) == b for a, b, _ in out):
                continue
            out.append((p, n, i))
        return tuple(sorted(out))

    original_state = simplify(clauses)
    attempts, best = [], None
    for mode in ("shortest", "weighted", "balanced", "frequency"):
        start, states, memo = time.perf_counter(), 0, {}

        def build(state):
            nonlocal states
            state = simplify(state)
            if state in memo:
                return memo[state]
            states += 1
            if states > STATE_LIMIT or time.perf_counter()-start > SECONDS_PER_MODE:
                raise Budget("state_or_time_limit")
            if not state:
                raise ValueError("Boolean cover has an uncovered assignment")
            complete = [i for p, n, i in state if not (p|n)]
            if complete:
                i = min(complete, key=lambda j: (leaves[j]["bytes"], j))
                result = (("leaf", i), 1, 0)
                memo[state] = result
                return result
            counts, weights = defaultdict(lambda: [0, 0]), defaultdict(lambda: [0.0, 0.0])
            for p, n, i in state:
                weight = 2.0**(-(p|n).bit_count())
                for side, mask in enumerate((p, n)):
                    while mask:
                        bit = mask & -mask
                        k = bit.bit_length()-1
                        counts[k][side] += 1
                        weights[k][side] += weight
                        mask -= bit
            candidates = list(counts)
            if mode == "shortest":
                p, n, _ = min(state, key=lambda x: ((x[0]|x[1]).bit_count(), leaves[x[2]]["bytes"], x[2]))
                candidates = [k for k in candidates if (p|n) >> k & 1]
            if mode in ("shortest", "weighted"):
                k = max(candidates, key=lambda k: (sum(weights[k]), min(weights[k]), sum(counts[k]), -k))
            elif mode == "balanced":
                k = max(candidates, key=lambda k: (min(counts[k]), sum(counts[k]), sum(weights[k]), -k))
            else:
                k = max(candidates, key=lambda k: (sum(counts[k]), min(counts[k]), sum(weights[k]), -k))
            bit = 1 << k
            left = build(tuple((p & ~bit, n, i) for p, n, i in state if not n & bit))
            right = build(tuple((p, n & ~bit, i) for p, n, i in state if not p & bit))
            size = left[1]+right[1]
            if size > LEAF_LIMIT:
                raise Budget("expanded_leaf_limit")
            result = (("branch", k, left[0], right[0]), size, 1+max(left[2], right[2]))
            memo[state] = result
            return result

        try:
            abstract, count, depth = build(original_state)
            attempts.append({"mode": mode, "status": "complete_boolean_cover", "states": states,
                             "memo_entries": len(memo), "leaves": count, "depth": depth,
                             "seconds": time.perf_counter()-start})
            if best is None or (count, depth) < (best[0], best[1]):
                best = count, depth, mode, abstract
        except Budget as exc:
            attempts.append({"mode": mode, "status": "bounded_no_candidate", "reason": str(exc),
                             "states": states, "memo_entries": len(memo), "seconds": time.perf_counter()-start})

    chosen = []

    def remap_leaf(i, path):
        leaf = leaves[i]
        assert leaf["required"] <= set(path)
        position = {lit: j for j, lit in enumerate(path)}
        assert len(position) == len(path)

        def index(k, base):
            return k if k < base else base+position[leaf["path"][k-base]]

        def dual(terms):
            out = defaultdict(F)
            for k, q in terms:
                q = F(q)
                if q:
                    out[index(k, BASE_DUAL)] += q
            return [[k, str(q)] for k, q in sorted(out.items()) if q]

        products, halves, squares = leaf["tree"][1]
        combined = defaultdict(F)
        for a, b, q in products:
            q = F(q)
            if q:
                pair = tuple(sorted((index(a, BASE_NORMALS), index(b, BASE_NORMALS))))
                combined[pair] += q
        new_products = [[a, b, str(q)] for (a, b), q in sorted(combined.items()) if q]
        new_halves = [[m, p, q, dual(lo), dual(hi)] for m, p, q, lo, hi in halves]
        chosen.append({"source_leaf": i, "new_path_literals": path,
                       "required_literals": sorted(leaf["required"])})
        return ["q", [new_products, new_halves, squares]]

    def emit(node, path):
        if node[0] == "leaf":
            return remap_leaf(node[1], path)
        _, k, left, right = node
        a, b = atoms[k]
        return ["b", list(a), str(b), emit(left, path+[k+1]), emit(right, path+[-k-1])]

    report = {"status": "bounded_no_smaller_cover_found", "input_sha256": INPUT_SHA,
              "input_bytes": len(raw), "source_leaves": len(leaves), "exact_atoms": len(atoms),
              "all_original_path_indices": sum(len(x["path"]) for x in leaves),
              "required_path_indices": sum(len(x["used_path_indices"]) for x in leaves),
              "leaves_with_unused_path_rows": sum(len(x["used_path_indices"]) < len(x["path"]) for x in leaves),
              "contradictory_boolean_clauses_omitted": contradictory,
              "initial_clauses_after_exact_subsumption": len(original_state),
              "limits": {"expanded_leaves": LEAF_LIMIT, "memo_states_per_mode": STATE_LIMIT,
                         "seconds_per_mode": SECONDS_PER_MODE}, "attempts": attempts,
              "atom_rows": [[list(a), str(b)] for a, b in atoms],
              "no_rescaling_or_complement_equivalences": True,
              "squares_add_no_literals": True, "orientation": [], "alpha": "3/8",
              "script_sha256": sha(Path(__file__).read_bytes()),
              "exact_validation_status": "not_run_no_candidate", "lean_acceptance": False}
    if best is not None:
        count, depth, mode, abstract = best
        candidate = {"alpha": "3/8", "orientation": [], "tree": emit(abstract, [])}
        encoded = json.dumps(candidate, separators=(",", ":")).encode()
        report.update(candidate_leaves=count, candidate_depth=depth, candidate_bytes=len(encoded), selected_mode=mode)
        if count < len(leaves) or len(encoded) < len(raw):
            output = HERE / "alpha-3-8-global-cover.candidate.json"
            output.write_bytes(encoded)
            report.update(status="smaller_candidate_pending_exact_validation", output=str(output),
                          output_sha256=sha(encoded), chosen_leaves=chosen,
                          exact_validation_status="both_unchanged_full_domain_q_checkers_required")
    (HERE / "global-cover-report.json").write_bytes((json.dumps(report, sort_keys=True, indent=2)+"\n").encode())
    print(json.dumps({k: v for k, v in report.items() if k not in ("atom_rows", "chosen_leaves")}, sort_keys=True), flush=True)


if __name__ == "__main__":
    main()
