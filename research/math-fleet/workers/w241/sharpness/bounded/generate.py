"""Generate independently compiled Lean modules for the sharp H2 span refutation."""
import argparse
import gzip
import hashlib
import json
from pathlib import Path
import re
import sys

EXPECTED_PROOF = "0187a1a8cd376e83788b55a12fa6053d6f64bea35ea440b33972e2361d16616b"
EXPECTED_REFERENCE = "f18785b40227179c83d89e415e21a53ba03d8fb745d1a759f8f7437074cbc487"


def digest(data):
    return hashlib.sha256(data).hexdigest()


def generate(root, rules, certificate, output=None):
    sys.path[:0] = [str(root / "lean"), str(root / "cert")]
    from assemble import array, read_certificate, shards, tiered
    from geometric_cnf import instance

    original = next((root / "split/ready/proofs").glob("*.H1.lean")).read_bytes()
    if digest(original) != EXPECTED_REFERENCE:
        raise ValueError("unexpected kernel-accepted source template")
    if digest(gzip.decompress(certificate.read_bytes())) != EXPECTED_PROOF:
        raise ValueError("different bounded LRAT certificate")
    source = original.decode()
    variables, geometric = instance()
    rows = [(key, clause) for key, clause in geometric if key[0] not in {"joined35","joined44"} or
            key[2] - key[1] <= (11 if key[0] == "joined44" else 12)]
    if len(variables) != 1040 or len(rows) != 35735:
        raise ValueError("bounded CNF input mismatch")
    physical, clauses, hints = read_certificate(certificate, (variables, rows))
    n, stop = len(clauses)-len(hints), len(clauses)
    if len(hints) != 11143 or clauses[-1]:
        raise ValueError("the trimmed refutation does not end at the expected empty clause")

    modules = []
    if output is not None:
        output.mkdir(parents=True, exist_ok=True)

    def emit(name, imports, body, namespace=None):
        if namespace is not None:
            body = f"namespace {namespace}\n\n" + body.rstrip() + f"\n\nend {namespace}\n"
        text = "".join("import " + parent + "\n" for parent in imports) + "\n" + body
        if re.search(r"\b(?:sorry|admit|axiom|native_decide|sorryAx)\b", text):
            raise ValueError("unexpected proof escape in " + name)
        data = text.encode()
        modules.append({"name":name,"imports":imports,"bytes":len(data),"sha256":digest(data)})
        if output is not None:
            (output / (name + ".lean")).write_bytes(data)

    emit("BoundedRules", [], rules.read_text())
    calculus = source[source.index("namespace W93Rup"):source.index("end W93Rup")+len("end W93Rup")]
    emit("Propagation", ["Std"], calculus, "W241Bounds")
    proof_ns = "W241Bounds.W241Proof"
    geom_ns = "W241Bounds.W241Geom"
    literals = tiered("lit", clauses, 5, 6, 256)
    reasons = tiered("reason", hints, 7, 8, 512)
    emit("Literals", ["Std"], literals, proof_ns)
    emit("Reasons", ["Std"], reasons, proof_ns)
    checker = source[source.index("def db (i : Nat)"):source.index("set_option maxRecDepth 100000 in")]
    checker, changes = re.subn(r"reasonList \(i - [0-9]+\)", "reasonList (i - " + str(n) + ")", checker)
    if changes != 1:
        raise ValueError("unexpected database boundary in the template")
    checker = "def opp (l : Nat) : Nat := if l % 2 = 0 then l + 1 else l - 1\n" + checker
    emit("Checker", ["Propagation","Literals","Reasons"], checker, proof_ns)
    begin = source.index("namespace W241Geom") + len("namespace W241Geom")
    geom = source[begin:source.index("end W241Geom", begin)]
    geom, a = re.subn(r"def physical : Array Nat := #\[[^\n]+\]\n", array("physical",physical), geom)
    geom, b = re.subn(r"def units : List W40Rules\.Unit :=\s*\[.*?\]\n", "def units := h2Units\n", geom, flags=re.S)
    if (a,b) != (1,1):
        raise ValueError("unexpected geometry constant layout")
    emit("Geometry", ["Checker","BoundedRules"], geom, geom_ns)

    def emit_blocks(first, last, step, geometric_source):
        code, joined = shards(first, last, step, geometric_source)
        entries = re.findall(r"set_option maxRecDepth [^\n]+\nset_option maxHeartbeats 0 in\ndef [^\n]+\n", code)
        if "".join(entries) != code:
            raise ValueError("incomplete slice extraction")
        names = []
        for k in range(0, len(entries), 24):
            name = ("Geometric" if geometric_source else "Propagation") + f"Block{k//24:02d}"
            emit(name, ["Geometry" if geometric_source else "Checker"], "".join(entries[k:k+24]),
                 geom_ns if geometric_source else proof_ns)
            names.append(name)
        return names, joined

    proof_blocks, derived = emit_blocks(n, stop, 24, False)
    input_blocks, originals = emit_blocks(0, n, 64, True)
    last = stop - 1
    finish = f"""set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace W241Proof
theorem unsat (p : Nat → Prop) (hop : ∀ l, p l → ¬ p (opp l))
    (inputs : ∀ j, j < {n} → W93Rup.Satisfied p (db j)) : False := by
  have hx := W93Rup.replay (last := {last}) hop inputs
    (fun i lo hi => {derived} i lo (by omega)) {last} (by decide)
  have he : db {last} = [] := by decide +kernel
  rw [he] at hx
  obtain ⟨i,hi,_⟩ := hx
  simp at hi
end W241Proof
namespace W241Geom
theorem finiteOutcome (h : W40Coloring.Coloring) (hp : W40Coloring.Packet h)
    (hu : W40Rules.UnitsHold h units) : W40Coloring.Outcome h := by
  apply Classical.byContradiction
  intro hn
  apply W241Proof.unsat (model h) (opposite h)
  exact fun i hi => sourceSound hp hn hu ({originals} i (Nat.zero_le i) hi)
end W241Geom

theorem bounded_outcome_for_H2 (h : W40Coloring.Coloring) (hp : W40Coloring.Packet h)
    (units : W40Rules.UnitsHold h h2Units) : W40Coloring.Outcome h :=
  W241Geom.finiteOutcome h hp units

#print axioms bounded_outcome_for_H2
"""
    emit("Conclusion", [*proof_blocks,*input_blocks], finish, "W241Bounds")
    report = {"h2_signs":7,"geometric_variables":len(variables),"geometric_clauses":len(rows),
              "certified_originals":n,"learned_clauses":len(hints),"total_hints":sum(map(len,hints)),
              "last_clause":last,"literal_variables":len(physical),"certificate_sha256":EXPECTED_PROOF,
              "modules":modules}
    if output is not None:
        (output / "manifest.json").write_text(json.dumps(report,indent=2)+"\n")
    return report


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("worker_root",type=Path)
    parser.add_argument("rules",type=Path)
    parser.add_argument("certificate",type=Path)
    parser.add_argument("--output",type=Path)
    args=parser.parse_args()
    print(json.dumps(generate(args.worker_root,args.rules,args.certificate,args.output)))
