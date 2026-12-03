"""Capture, trim and independently replay binary LRAT for the two exact cut82 formulas."""
from collections import Counter
import hashlib
import json
import lzma
from pathlib import Path
import re
import resource
import subprocess
import time


here = Path(__file__).resolve().parent
out = here / "lrat"
out.mkdir(exist_ok=True)
solver = here.parents[2] / "lean-runtime/lean-4.33.1-linux/bin/cadical"
sha = lambda s: hashlib.sha256(s).hexdigest()
source = (here / "Cut82Residual.lean").read_text()
assert sha(source.encode()) == "7d7ea871a76864d5dd02fd80b0f397ffaef8a3bb22eef9a714bad79fa737d506"
core_expr = source.split("private def core (r : Nat → Prop) : Prop :=\n")[1].split("\n\n")[0]
core = [tuple((1+int(x))*(-1 if "¬" in line else 1) for x in re.findall(r"\br (\d+)\b", line))
        for line in core_expr.splitlines()]
assert len(core) == 2624 and all(core) and len(set(core)) == len(core)
(out / "core.cnf").write_bytes(
    ("p cnf 218 2624\n" + "".join(" ".join(map(str, c)) + " 0\n" for c in core)).encode())
assert sha((out/"core.cnf").read_bytes()) == "82e65881bf907a18132a19c963a28bfc2493cded40f79d95cdb1c12dc4cd076f"


def parse_actions(raw):
    """Lean 4.33.1 Std.Tactic.BVDecide.LRAT.Parser.Binary wire format."""
    pos = 0
    def value():
        nonlocal pos
        n = shift = 0
        while True:
            byte = raw[pos]
            pos += 1
            assert not (shift >= 32 or shift == 28 and byte > 15)
            n |= (byte & 127) << shift
            if byte < 128:
                return (-1 if n % 2 else 1) * (n//2)
            shift += 7
    def sequence():
        nonlocal pos
        seq = []
        while raw[pos] != 0:
            seq.append(value())
        pos += 1
        return tuple(seq)
    actions = []
    while pos < len(raw):
        tag = chr(raw[pos])
        pos += 1
        if tag == "a":
            i, clause, hints = value(), sequence(), sequence()
            assert i > 0
            actions.append(("a", i, clause, hints))
        else:
            assert tag == "d"
            ids = sequence()
            assert all(i > 0 for i in ids)
            actions.append(("d", 0, (), ids))
    return actions


def serialize(actions):
    raw = bytearray()
    def value(i):
        assert i != 0
        n = 2*abs(i) + int(i < 0)
        while n >= 128:
            raw.append(128 + n % 128)
            n //= 128
        raw.append(n)
    def sequence(ids):
        for v in ids:
            value(v)
        raw.append(0)
    for tag, i, clause, hints in actions:
        raw.extend(tag.encode())
        if tag == "a":
            value(i)
            sequence(clause)
        sequence(hints)
    return bytes(raw)


def rup_conflict(clause, hints, db):
    assignment = {}
    for lit in clause:
        if abs(lit) in assignment and assignment[abs(lit)] != (lit < 0):
            return True
        assignment[abs(lit)] = lit < 0
    for i in hints:
        open_lits = set()
        for lit in db[i]:
            truth = assignment.get(abs(lit))
            if truth is None:
                open_lits.add(lit)
            else:
                assert truth != (lit > 0), "non-unit satisfied reason"
        if not open_lits:
            return True
        assert len(open_lits) == 1, "reason does not propagate"
        lit = next(iter(open_lits))
        assignment[abs(lit)] = lit > 0
    return False


def replay(actions, input_clauses):
    db = dict(enumerate(input_clauses, 1))
    final = None
    for tag, i, c, hs in actions:
        if tag == "d":
            for d in hs:
                db.pop(d, None)
            continue
        assert i not in db and all(h > 0 for h in hs), "distinct RUP clauses required"
        assert rup_conflict(c, hs, db), ("missing conflict", i)
        db[i] = c
        if not c:
            final = i
    assert final is not None
    return final


def capture(label, cnf):
    raw_cnf = cnf.read_bytes()
    inp = [tuple(map(int, l.split()[:-1])) for l in raw_cnf.decode().splitlines() if l and l[0] not in "pc"]
    n = len(inp)
    t = time.monotonic()
    proof_path = out / (label + ".lrat")
    def file_limit():
        resource.setrlimit(resource.RLIMIT_FSIZE, (20*1024*1024, 20*1024*1024))
    res = subprocess.run([str(solver), "-q", "-t", "12", "--lrat=true", "--binary=true",
                          "-f", str(cnf), str(proof_path)], stdout=subprocess.PIPE,
                         stderr=subprocess.STDOUT, timeout=14, preexec_fn=file_limit)
    raw = proof_path.read_bytes()
    assert res.returncode == 20 and res.stdout == b"s UNSATISFIABLE\n"
    actions = parse_actions(raw)
    assert serialize(actions) == raw
    by_id = {i: (tag, i, c, hs) for tag, i, c, hs in actions if tag == "a"}
    assert len(by_id) == sum(a[0] == "a" for a in actions)
    assert not any(h < 0 for _, _, _, hs in by_id.values() for h in hs)
    empty = replay(actions, inp)
    used = {empty}
    for i in sorted(by_id, reverse=True):
        if i in used:
            assert all(h < i for h in by_id[i][3])
            used.update(by_id[i][3])
    original_inputs = sorted(i for i in used if i <= n)
    retained = [a for a in actions if a[0] == "a" and a[1] in used]
    mapping = {i: i for i in original_inputs}
    trimmed = []
    for _, i, c, hs in retained:
        assert i > n
        mapping[i] = new_id = n + len(trimmed) + 1
        # All steps are reverse-unit-propagation additions. Keeping old clauses
        # is therefore sound; deletion steps are not needed for this small proof.
        trimmed.append(("a", new_id, c, tuple(mapping[h] for h in hs)))
    tb = serialize(trimmed)
    assert parse_actions(tb) == trimmed and replay(trimmed, inp) == trimmed[-1][1]
    (out/(label + "-trimmed.lrat")).write_bytes(tb)
    digest = {"input_original_clauses_used":len(original_inputs),"retained_additions_including_empty":len(trimmed),
              "original_hints_count":sum(len(a[3]) for a in by_id.values()),"trimmed_hints_count":sum(len(a[3]) for a in trimmed),
              "retained_clause_literals_count":sum(len(a[2]) for a in trimmed),
              "total_input_clauses":n,"total_additions_including_empty":len(by_id),"deletion_records":sum(a[0]=="d" for a in actions),
              "rat_additions":0,"maximum_retained_board_variable_dimacs":max(abs(v) for a in trimmed for v in a[2]),
              "original_empty_id":empty,"trimmed_empty_id":trimmed[-1][1],"raw_binary_bytes":len(raw),
              "raw_binary_sha256":sha(raw),"trimmed_binary_bytes":len(tb),"trimmed_binary_sha256":sha(tb),
              "trimmed_xz_preset6_bytes":len(lzma.compress(tb,preset=6)),
              "trimmed_hex_character_count":len(tb)*2,"input_dimacs_sha256":sha(raw_cnf),"caDiCaL_exit":res.returncode,
              "native_timing_including_python_replays_seconds":round(time.monotonic()-t,3)}
    return digest


t0 = time.monotonic()
result = {label: capture(label, cnf) for label, cnf in [("canonical", here/"cut82.cnf"), ("core", out/"core.cnf")]}
result["native_elapsed_seconds"] = round(time.monotonic()-t0,3)
result["lean_kernel_check"] = False
result["proof_validation"] = "Both original and renumbered dependency-trimmed streams were checked by a separate Python RUP hint replay against the exact stated input; this is external evidence only."
result["format"] = "Lean 4.33.1 binary LRAT. The trim keeps the transitive set of additions required by the empty clause, packs the addition IDs, preserves original input IDs, and omits deletion records. All additions are RUP, and exact replays passed without deletions."
result["max_persisted_binary_bytes_budget"] = 64*1024*1024
result["actual_binary_bytes_for_all_four_streams"] = sum(x.stat().st_size for x in out.glob("*.lrat"))
(out/"CERTIFICATES.json").write_text(json.dumps(result,indent=2)+"\n")
print(json.dumps(result,indent=2))
