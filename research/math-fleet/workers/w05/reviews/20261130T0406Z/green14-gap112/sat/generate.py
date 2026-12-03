"""Materialize the exact cut82 residual and a kernel-proof-producing grind trial."""
from collections import Counter
import hashlib
import json
from pathlib import Path
import re
import os
import subprocess


folder = Path(__file__).resolve().parent
workspace = folder.parents[2]
source = folder.parent / "fleet-handoffs/Green14W315Gap112.lean"
original = source.read_bytes()
digest = lambda data: hashlib.sha256(data).hexdigest()
assert digest(original) == "a1c993a940d28b5bf7618d2ba599607e9d26a9bd2ff3e38eeb8965ca6b61ef89"
lean = original.decode()
board = 218
stride = 9


def point(p):
    return 1 << (stride * p)


def choose(state, p):
    available, marked, reflected, doubled, even_half, odd_half = state
    unavailable = ((reflected << (2*stride*p)) >> (stride*(board-1))
                   | doubled >> (stride*p)
                   | (even_half if p % 2 == 0 else odd_half) << (stride*((p+1)//2)))
    return (available & ~unavailable | point(p), marked | point(p),
            reflected | point(board-1-p), doubled | point(2*p),
            even_half | (point(p//2) if p % 2 == 0 else 0),
            odd_half | (point(p//2) if p % 2 == 1 else 0))


def erase(state, p):
    return (state[0] & ~point(p), *state[1:])


initial = (int(re.search(r"private def blankMask : Nat := (0x[0-9a-f]+)", lean)[1], 16), 0, 0, 0, 0, 0)
assert initial[0] == sum(point(p) for p in range(board) if p not in [109, 110, 111])
for p in (108, 112, 217):
    initial = choose(initial, p)
states = {0: initial}
parents = {}
for i, action, j, pos in re.findall(r"private def cutState(\d+) : State := (choose|erase) cutState(\d+) (\d+)", lean):
    i, j, pos = int(i), int(j), int(pos)
    states[i] = (choose if action == "choose" else erase)(states[j], pos)
    parents[i] = (j, action, pos)
assert "check_sound 218 cutState82 3309 (by decide +kernel)" in lean
state = states[82]
blue = {p for p in range(board) if not state[0] & point(p)}
red = {p for p in range(board) if state[1] & point(p)}
assert red.isdisjoint(blue)
unknown = set(range(board)) - red - blue
ancestry = []
index = 82
while index:
    previous, op, pos = parents[index]
    ancestry.append((index, op, pos))
    index = previous
ancestry.reverse()

# A second simulation uses sets of point positions. It enumerates ordinary
# 3-term arithmetic progressions through two marked points on each choice.
available_set = set(range(board)) - {109, 110, 111}
marked_set = set()
for op, p in [("choose", p) for p in (108, 112, 217)] + [(a, p) for _, a, p in ancestry]:
    if op == "erase":
        available_set.discard(p)
        continue
    blocked = set()
    for q in marked_set:
        blocked.update((2*p-q, 2*q-p))
        if (p+q) % 2 == 0:
            blocked.add((p+q)//2)
    available_set.difference_update(blocked)
    available_set.add(p)
    marked_set.add(p)
assert available_set == set(range(board))-blue and marked_set == red

residual = {}
counts = Counter()
for k in (3, 15):
    for step in range(1, (board-1)//(k-1)+1):
        for start in range(board-(k-1)*step):
            ps = tuple(start + i*step for i in range(k))
            counts[f"original_{k}"] += 1
            if any(p in (blue if k == 3 else red) for p in ps):
                counts[f"satisfied_{k}"] += 1
                continue
            clause = tuple((p+1)*(1 if k == 15 else -1) for p in ps if p in unknown)
            assert clause
            residual.setdefault(clause, (k, start, step))
            counts[f"unsatisfied_or_open_{k}"] += 1

# Only remove clauses already entailed by a contained clause. All unique
# clauses, including these subsumed ones, are rendered in the residual theorem.
ordered = sorted(residual, key=lambda c: (len(c), c))
retained = []
by_literal = {}
for c in ordered:
    lits = set(c)
    if any(s <= lits for lit in c for s in by_literal.get(lit, ())):
        continue
    retained.append(c)
    by_literal.setdefault(c[0], []).append(lits)

dimacs = (f"p cnf {board} {len(retained)}\n"
          + "".join(" ".join(str(v) for v in c) + " 0\n" for c in retained))
cnf_file = folder / "cut82.cnf"
cnf_file.write_text(dimacs)

# The external solver only selects ORIGINAL input clause indices. No derived
# clause, solver verdict or trace will be trusted by the Lean theorem.
solver = workspace / "lean-runtime/lean-4.33.1-linux/bin/cadical"
rd, wr = os.pipe()
args = [str(solver), "-q", "-t", "12", "--lrat=true", "--binary=false",
        "-f", str(cnf_file), f"/dev/fd/{wr}"]
with (folder/"core-selection.log").open("wb") as log:
    proc = subprocess.Popen(args, pass_fds=(wr,), stdout=log, stderr=subprocess.STDOUT)
os.close(wr)
dependencies = {}
empty_id = None
trace_bytes = 0
trace_sha = hashlib.sha256()
with os.fdopen(rd, "rb") as trace:
    for line in trace:
        trace_bytes += len(line)
        trace_sha.update(line)
        if trace_bytes > 24*1024*1024:
            proc.terminate()
            continue
        parts = line.strip().split()
        if len(parts) < 3 or b"d" in parts[:2]:
            continue
        vals = [int(v) for v in parts]
        if vals[0] <= 0 or vals[-1] != 0:
            continue
        sep = vals.index(0, 1)
        leaf = vals[0]
        dependencies[leaf] = tuple(abs(i) for i in vals[sep+1:-1])
        if sep == 1:
            empty_id = leaf
result = proc.wait()
ids = set(range(1, len(retained)+1))
if result == 20 and empty_id is not None and trace_bytes <= 24*1024*1024:
    seen = set()
    deps = [empty_id]
    while deps:
        j = deps.pop()
        if j in seen:
            continue
        seen.add(j)
        if j in dependencies:
            deps.extend(dependencies[j])
        else:
            assert j in ids
    ids &= seen
core = [retained[i-1] for i in sorted(ids)]
core_set = set(core)
others = [c for c in ordered if c not in core_set]
assert core_set | set(others) == set(residual) and core_set.isdisjoint(others)


def formula(c):
    names = [f"r {abs(i)-1}" for i in c]
    if c[0] < 0:
        assert all(i < 0 for i in c)
        return "(¬ (" + " ∧ ".join(names) + "))"
    assert all(i > 0 for i in c)
    return "(" + " ∨ ".join(names) + ")"


def conjunction(parts):
    if not parts:
        return "True"
    if len(parts) == 1:
        return parts[0]
    mid = len(parts)//2
    return "(" + conjunction(parts[:mid]) + " ∧\n " + conjunction(parts[mid:]) + ")"


def definition(name, clauses):
    return f"private def {name} (r : Nat → Prop) : Prop :=\n  " + conjunction([formula(c) for c in clauses]) + "\n\n"


heading = "import Lean\n\nnamespace Green112Grind\n\nset_option maxRecDepth 30000\nset_option maxHeartbeats 0\n\n"
assert core
body = heading + definition("core", core)
body += """set_option pp.maxSteps 150 in
private theorem coreUnsat (r : Nat → Prop) (conditions : core r) : False := by
  unfold core at conditions
  grind (splits := 256) (ematch := 0) -verbose -ext -funext -lia -linarith -ring -ac -order -mbtc only

#print axioms coreUnsat

"""
body += definition("additional", others)
body += """private def residual (c : Nat → Bool) : Prop :=
  core (fun p => c p = true) ∧ additional (fun p => c p = true)

theorem cut82ResidualUnsat (c : Nat → Bool) (conditions : residual c) : False :=
  coreUnsat (fun p => c p = true) conditions.1

#print axioms cut82ResidualUnsat

end Green112Grind
"""
target = folder / "Cut82Residual.lean"
target.write_text(body)
info = {
    "proof_source_sha256": digest(original), "board": board, "cut": 82, "heap_index": 3309,
    "states": [hex(x) for x in state], "ancestry": ancestry,
    "forced_red": sorted(red), "forced_blue": sorted(blue), "free_count": len(unknown),
    "initial_clause_counts": dict(counts), "unique_residual": len(residual),
    "after_subsumption": len(retained), "native_suggested_original_clauses": len(core),
    "residual_outside_suggested_core": len(others),
    "core_sha256": digest(("\n".join(map(str,core))+"\n").encode()),
    "source_bytes": target.stat().st_size, "source_sha256": digest(target.read_bytes()),
    "cnf_sha256": digest(cnf_file.read_bytes()), "solver_exit": result,
    "native_selection_seconds_limit": 12, "native_trace_bytes": trace_bytes,
    "native_trace_sha256": trace_sha.hexdigest(), "trace_empty_id": empty_id,
    "solver_binary_sha256": digest(solver.read_bytes()), "lean_import": "Lean"
}
(folder / "ENCODING.json").write_text(json.dumps(info, indent=2) + "\n")
print({k: info[k] for k in ["free_count","unique_residual","after_subsumption","native_suggested_original_clauses","solver_exit","source_bytes"]})
