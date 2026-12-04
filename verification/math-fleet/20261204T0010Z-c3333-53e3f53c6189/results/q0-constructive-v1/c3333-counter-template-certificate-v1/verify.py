"""Replay both shared counter templates against the saved DIMACS file, without its builder or ledgers."""
import argparse
import hashlib
import json
from collections import Counter, defaultdict, deque
from pathlib import Path


HERE = Path(__file__).resolve().parent
CNF = HERE.parent / "c3333-direct-rup-witnesses" / "base.cnf"
BASE_SHA = "b50f38082f5d860178be57e80ed28a19b2fdca3720ef8cace679b04afe2e56de"
STRONG_SHA = "b25a92d87681181f5fe6658f9eacc64efd7fd1280ef8e2c8a7dba06022a74906"
# One-based variable placeholders: inputs in order, then sum, then carry.
SCHEMAS = {
    2: [[1, 2, -3], [-1, -2, -3], [1, -2, 3], [-1, 2, 3],
        [-1, -2, 4], [1, -4], [2, -4]],
    3: [[1, 2, 3, -4], [1, 2, -3, 4], [1, -2, 3, 4], [1, -2, -3, -4],
        [-1, 2, 3, 4], [-1, 2, -3, -4], [-1, -2, 3, -4], [-1, -2, -3, 4],
        [-1, -2, 5], [-1, -3, 5], [-2, -3, 5], [1, 2, -5], [1, 3, -5], [2, 3, -5]],
}
SLOT_NAMES = [f"q{q}_{name}" for q in range(4) for name in ["area", "axis0", "axis1", "axis2", "axis3"]]


def require(condition, message):
    if not condition:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def canonical(value):
    return json.dumps(value, separators=(",", ":")).encode()


def pinned_rows(path):
    data = path.read_bytes()
    require(sha(data) in {BASE_SHA, STRONG_SHA}, f"unexpected CNF hash: {path}")
    lines = data.splitlines(keepends=True)
    require(sha(b"p cnf 11258 75228\n" + b"".join(lines[1:75229])) == BASE_SHA, "base prefix")
    return lines


def balance(boundary, gates, outputs):
    """The right position i matches left position permutation[i], in literal space."""
    left = list(boundary)
    right = [out for k, out in enumerate(outputs) for _ in range(2**k)]
    for level, inputs, sum_id, carry_id in gates:
        weight = 2**level
        left.extend(([sum_id] + [carry_id, carry_id]) * weight)
        right.extend(inputs * weight)
    require(Counter(left) == Counter(right), "weighted signed occurrence identity")
    used = defaultdict(deque)
    for i, lit in enumerate(left):
        used[lit].append(i)
    perm = [used[lit].popleft() for lit in right]
    require(sorted(perm) == list(range(len(left))) and [left[i] for i in perm] == right, "bijection")
    return {"length": len(left), "right_to_left_zero_based": perm}


def check_graph(graph, family):
    arity = graph["arity"]
    require(arity == {"area": 64, "axis": 49}[family], "template arity")
    boundary = [-i-1 for i in range(arity)]
    frontier = {(0, r) for r in boundary}
    gates = []
    for i, (level, *inputs) in enumerate(graph["gates"]):
        require(0 <= level < 7 and len(inputs) in SCHEMAS, "gate arity or level")
        for r in inputs:
            require((level, r) in frontier, f"{family} gate {i}: occurrence unavailable")
            frontier.remove((level, r))
        s, c = 2*i+1, 2*i+2
        frontier.update(((level, s), (level+1, c)))
        gates.append((level, inputs, s, c))
    outputs = graph["outputs"]
    require(frontier == set(enumerate(outputs)), f"{family}: unfinished occurrence frontier")
    require(len(outputs) == (7 if family == "area" else 6), "terminal width")
    counts = Counter(len(g[1]) for g in gates)
    require(counts == ({3: 57, 2: 6} if family == "area" else {3: 43, 2: 3}), "gate counts")
    return gates, balance(boundary, gates, outputs)


def clause_bytes(clause):
    return (" ".join(map(str, clause)) + " 0\n").encode()


def terminal_rows(slot):
    out, terminal = slot["outputs"], slot["terminal"]
    if slot["template"] == "area":
        require(terminal == {"modulus": 5, "residue": 1}, "area predicate")
        return [[-v if value >> k & 1 else v for k, v in enumerate(out)]
                for value in range(2**len(out)) if value % 5 != 1]
    units = [v if 25 >> k & 1 else -v for k, v in enumerate(out)]
    require(terminal == {"sum": 25, "units": units}, "axis predicate or terminal units")
    return [[literal] for literal in units]


def replay_slot(slot, graph, abstract_gates, cert, lines):
    first, last_gate, last = slot["rows"]
    low, high = slot["allocation"]
    boundary = slot["boundary"]
    family = slot["template"]
    require(len(boundary) == graph["arity"] and all(0 < abs(v) <= 9150 for v in boundary), "boundary")
    require(len(set(map(abs, boundary))) == (64 if family == "area" else 43), "boundary aliases")
    require(sum(v < 0 for v in boundary) == (0 if family == "area" else 24), "boundary signs")
    resolve = lambda r: boundary[-r-1] if r < 0 else low-1+r
    outputs = [resolve(r) for r in graph["outputs"]]
    require(outputs == slot["outputs"] and high-low+1 == 2*len(abstract_gates), "allocation or outputs")
    pos = first
    concrete = []
    for level, refs, s, c in abstract_gates:
        ins = [resolve(r) for r in refs]
        s, c = resolve(s), resolve(c)
        require(all(abs(v) < s for v in ins) and c == s+1, "freshSequence")
        substitution = [*ins, s, c]
        for schema_row in SCHEMAS[len(ins)]:
            row = [substitution[abs(p)-1] * (1 if p > 0 else -1) for p in schema_row]
            require(lines[pos] == clause_bytes(row), f"{slot['label']}: saved gate row {pos}")
            pos += 1
        concrete.append((level, ins, s, c))
    require(pos == last_gate+1, "last gate row")
    # Transport the formal permutation to each concrete signed substitution. It remains a
    # valid permutation even when distinct input positions map to the same signed literal.
    lhs = [*boundary]
    rhs = [v for k, v in enumerate(outputs) for _ in range(2**k)]
    for level, ins, s, c in concrete:
        lhs.extend([s, c, c] * 2**level)
        rhs.extend(ins * 2**level)
    require([lhs[i] for i in cert["right_to_left_zero_based"]] == rhs, "instantiated permutation")
    suffix = terminal_rows(slot)
    for row in suffix:
        require(lines[pos] == clause_bytes(row), f"{slot['label']}: saved terminal row {pos}")
        pos += 1
    require(pos == last+1, "last terminal row")
    # Work from parsed saved rows, then compare all 64 or 128 assignments to their numerical predicate.
    saved = [list(map(int, line.split()[:-1])) for line in lines[last_gate+1:last+1]]
    for value in range(2**len(outputs)):
        bits = {v: bool((value >> i) & 1) for i, v in enumerate(outputs)}
        holds = all(any(bits[abs(v)] == (v > 0) for v in row) for row in saved)
        require(holds == (value % 5 == 1 if family == "area" else value == 25), "terminal truth table")
    return {"label": slot["label"], "rows": [first, last], "allocation": [low, high],
            "signed_boundary_sha256": sha(canonical(boundary)),
            "ordered_gates_sha256": sha(canonical(concrete)),
            "saved_clause_bytes_sha256": sha(b"".join(lines[first:last+1])),
            "terminal_rows": [last_gate+1, last]}


def verify(cnf):
    lines = pinned_rows(cnf)
    graphs = json.loads((HERE / "templates.json").read_bytes())
    slots = [json.loads(line) for line in (HERE / "slots.jsonl").read_bytes().splitlines()]
    require(set(graphs) == {"area", "axis"} and [s["label"] for s in slots] == SLOT_NAMES, "slot coverage")
    checked = {label: check_graph(graph, label) for label, graph in graphs.items()}
    rows = []
    row, aux = 61397, 9283
    for slot in slots:
        label, family = slot["label"], slot["template"]
        require(family == ("area" if label.endswith("_area") else "axis"), "slot family")
        require(slot["rows"][0] == row and slot["allocation"][0] == aux, "disconnected block")
        gates, cert = checked[family]
        rows.append(replay_slot(slot, graphs[family], gates, cert, lines))
        row, aux = slot["rows"][2]+1, slot["allocation"][1]+1
    require((row, aux) == (75229, 11259), "suffix end")
    shape_counts = Counter(s["template"] for s in slots)
    return {
        "scope": "Offline finite certificate for all 20 post-cross slots",
        "base_cnf_sha256": BASE_SHA, "slots_by_template": dict(shape_counts),
        "saved_clause_rows": [61397, row-1], "saved_clauses": row-61397,
        "gate_rows": sum(s["rows"][1]-s["rows"][0]+1 for s in slots),
        "gates": sum(len(checked[s["template"]][0]) for s in slots),
        "boundary_occurrences": sum(len(s["boundary"]) for s in slots),
        "fresh_ids": [9283, aux-1], "terminal_units": sum(len(s["terminal"].get("units", [])) for s in slots),
        "residue_blockers": sum(s["rows"][2]-s["rows"][1] for s in slots if s["template"] == "area"),
        "terminal_assignments_checked": sum(2**len(s["outputs"]) for s in slots),
        "shared_permutation_lengths": {label: perm["length"] for label, (_, perm) in checked.items()},
        "slot_digests": rows, "lean_executed_for_certificate": False, "full_root_accepted": False,
    }, {label: perm for label, (_, perm) in checked.items()}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cnf", type=Path, default=CNF)
    parser.add_argument("--show-permutation", choices=("area", "axis"))
    args = parser.parse_args()
    receipt, perms = verify(args.cnf)
    print(json.dumps(perms[args.show_permutation] if args.show_permutation else receipt, indent=2))


if __name__ == "__main__":
    main()
