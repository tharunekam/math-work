"""Build W114's original 47 subtree as small Lean modules with explicit zero obligations.

Its 3,972 positive records are in postorder. Each generated proof uses the exact
historical price/children or terminal theorem, plus its actual child proofs.
Only the 4,958 named ZeroThree.Valid obligations remain as parameters of finish47.
"""
import argparse
import hashlib
import json
from pathlib import Path

from audit_graph import ZERO, ZERO_BLOB, audit, key, records
from catalogue import CATALOGUE, GZIP_BLOB, ROOT, ROOT_BLOB, checked_bytes, child, factors, natural, proposition

WIDTH = 32
MODULE = "MathFleet.W406.Forest47."
DIRECTORY = Path("MathFleet/W406/Forest47")

def name(index, width=4):
    return str(index).zfill(width)

def prices(witness):
    scalars = [natural(witness[k]) for k in ("z", "H", "e", "scale", "rate")]
    return "⟨" + ",".join(scalars + [factors(witness["costs"])]) + "⟩"

def historical_group(first, rows):
    """Reproduce the checked source of the original 125 historical numerical modules."""
    body = ["import MathFleet.W406.CatalogueCore", "open MathFleet.W406.PositiveNative",
            "set_option maxRecDepth 131072", "set_option maxHeartbeats 100000000", "namespace Catalogue"]
    for number, row in enumerate(rows, first):
        theorem = "row_" + name(number, 5)
        body.append(f"theorem {theorem} : {proposition(row)} = true := by decide +kernel")
        body.append(f"#print axioms {theorem}")
    return "\n".join([*body, "end Catalogue", ""])

def cut_parameters(zero):
    body = ["import MathFleet.W114.ZeroThree", "",
            "/-! The 4,958 original W114 zero-root obligations, in their recorded inventory order. -/",
            "namespace MathFleet.W406.Forest47", "open MathFleet.W114", ""]
    groups = range((len(zero) + WIDTH - 1) // WIDTH)
    for group in groups:
        body.append(f"structure CutGroup{name(group, 3)} : Prop where")
        first = group * WIDTH
        for index, record in enumerate(zero[first:first + WIDTH], first):
            s = record["state"]
            body.append(f"  z{name(index)} : ZeroThree.Valid {s['level']} {s['b']} {s['D']} {factors(s['X'])}")
        body.append("")
    body.append("structure CutProofs : Prop where")
    body.extend(f"  g{name(g, 3)} : CutGroup{name(g, 3)}" for g in groups)
    return "\n".join([*body, "", "end MathFleet.W406.Forest47", ""])

def check_factors(positive, zero):
    for row in [*positive, *zero]:
        state = row["state"]
        xs = state["X"]
        if xs != sorted(set(xs)) or not all(1 < x <= state["b"] for x in xs):
            raise ValueError(f"invalid original factor list in {state}")

def assembly_groups(positive, zero):
    pos_index = {key(row["state"]): i for i, row in enumerate(positive)}
    zero_index = {key(row["state"]): i for i, row in enumerate(zero)}
    needs_cuts = []
    modules = {}
    for first in range(0, len(positive), WIDTH):
        group = first // WIDTH
        part = positive[first:first + WIDTH]
        previous = "Block" + name(group - 1, 3) if group else "Cuts"
        body = ["import MathFleet.W406.PositiveForest", "import " + MODULE + previous]
        for fact_group in range((first + 1) // WIDTH, (first + len(part)) // WIDTH + 1):
            body.append("import " + MODULE + "Facts" + name(fact_group, 3))
        body.extend(["", "/-! Postorder assembly of the immutable W114 47 certificate. -/",
                     "namespace MathFleet.W406.Forest47", "open MathFleet.W114 MathFleet.W406.PositiveForest", ""])
        for i, row in enumerate(part, first):
            state, witness = row["state"], row["witness"]
            children = witness["children"]
            uses_cuts = any(c["c"] == 0 or needs_cuts[pos_index[key(c)]] for c in children)
            needs_cuts.append(uses_cuts)
            parameter = " (cuts : CutProofs)" if uses_cuts else ""
            fact = "Catalogue.row_" + name(i + 1, 5)  # historical row zero is the initial 43 state
            body.append(f"theorem node{name(i)}{parameter} : Fits {state['level']} {child(state)} :=")
            if witness.get("terminal"):
                body.append(f"  terminal (by decide) {fact}")
            else:
                ready = ".nil"
                for s in reversed(children):
                    if s["c"] == 0:
                        z = zero_index[key(s)]
                        proof = (f"(ZeroThree.derive_of_valid (xs := {factors(s['X'])}) (by decide) (by decide) "
                                 f"cuts.g{name(z // WIDTH, 3)}.z{name(z)})")
                    else:
                        index = pos_index[key(s)]
                        proof = f"(node{name(index)} cuts)" if needs_cuts[index] else f"node{name(index)}"
                    ready = f"(.cons {proof} {ready})"
                exact_children = "[" + ",".join(map(child, children)) + "]"
                body.extend([f"  step {child(state)} {prices(witness)} {exact_children} {fact}", f"    {ready}"])
            body.append("")
        modules["Block" + name(group, 3)] = "\n".join([*body, "end MathFleet.W406.Forest47", ""])
    return modules, len(needs_cuts) - sum(needs_cuts)

def root_proof(index):
    return "\n".join(["import " + MODULE + "Block" + name(index // WIDTH, 3), "",
                     "/-! W114's complete positive continuation from the 4,958 original zero cuts. -/",
                     "namespace MathFleet.W406.Forest47", "open MathFleet.W114", "",
                     "theorem finish47 (cuts : CutProofs) : Derives 45 47 1 268435456 {13,19,31,43,47} := by",
                     "  have h : ([13,19,31,43,47] : List Nat).toFinset = ({13,19,31,43,47} : Finset Nat) := by decide",
                     "  rw [← h]", f"  exact node{name(index)} cuts", "", "#print axioms finish47",
                     "end MathFleet.W406.Forest47", ""])

def render(evidence):
    checked_graph = audit(evidence)
    positive = records(evidence, CATALOGUE, GZIP_BLOB)
    zero = records(evidence, ZERO, ZERO_BLOB)
    check_factors(positive, zero)
    initial = json.loads(checked_bytes(evidence / ROOT, ROOT_BLOB))["root"]
    rows = [initial, *positive]
    modules = {"Cuts": cut_parameters(zero)}
    for first in range(0, len(rows), WIDTH):
        modules["Facts" + name(first // WIDTH, 3)] = historical_group(first, rows[first:first + WIDTH])
    assembled, closed = assembly_groups(positive, zero)
    modules.update(assembled)
    modules["Root"] = root_proof(len(positive) - 1)
    receipt = {"positive_states": len(positive), "positive_priced": len(positive) - checked_graph["positive_terminal"],
               "positive_terminal": checked_graph["positive_terminal"], "closed_without_zero_boundaries": closed,
               "conditional_on_zero_boundaries": len(positive) - closed, "positive_edges": checked_graph["positive_edges"],
               "zero_edges": checked_graph["zero_edges"], "historical_numeric_proofs": len(rows),
               "historical_fact_modules": (len(rows) + WIDTH - 1) // WIDTH, "assembly_modules": len(assembled),
               "files": len(modules)}
    return modules, receipt

def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("evidence", type=Path, help="the immutable W114 evidence checkout")
    p.add_argument("root", type=Path, help="output Lean module root")
    p.add_argument("--compare", type=Path, help="verify every generated source hash against the independent manifest")
    args = p.parse_args()
    modules, receipt = render(args.evidence)
    hashes = {}
    for module, content in modules.items():
        path = DIRECTORY / (module + ".lean")
        hashes[str(path)] = hashlib.sha256(content.encode()).hexdigest()
        dest = args.root / path
        dest.parent.mkdir(parents=True, exist_ok=True)
        dest.write_text(content)
    manifest = {"counts": receipt, "source_sha256": hashes}
    if args.compare is not None and json.loads(args.compare.read_text()) != manifest:
        raise ValueError("original inventory, generated sources, or closed subtree count differs from the independent manifest")
    print(json.dumps(manifest, indent=2, sort_keys=True))

if __name__ == "__main__":
    main()
