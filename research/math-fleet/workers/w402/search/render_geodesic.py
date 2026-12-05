"""Render independently checked geodesic rows into ordinary Lean kernel decisions."""
import argparse
import json
from pathlib import Path

from audit_geodesic import inspect_certificate
from render_blocks import JOIN, lean_action, lean_list, lookup


def render(data):
    inspect_certificate(data)
    if data["exact_two"]:
        raise ValueError("the guarded Lean replay currently uses only shorter-route witnesses")
    bound, distance, rows = data["bound"], data["distance"], data["rows"]
    out = ["import GeodesicPlacement", "", f"namespace W402.Distance{distance}", "", "open SimpleGraph", ""]
    for idx, (n, edges, pivot, seen, actions) in enumerate(rows):
        branches = []
        routes = []
        for action in actions:
            if isinstance(action, dict) and "route" in action:
                branches.append(lean_action(None))
                routes.append(lean_list(action["route"][1:]))
            else:
                branches.append(lean_action(action))
                routes.append("[]")
        links = lean_list(f"({a},{b})" for a, b in edges)
        out.extend([f"private def row{idx} : SearchRow × List (List ℕ) :=",
                    f"  (⟨{n},{links},{pivot},{lean_list(seen)},{lean_list(branches)}⟩,",
                    f"   {lean_list(routes)})", ""])
    out.extend(["private def entry (i : ℕ) : SearchRow × List (List ℕ) :=",
                "  " + lookup(0, len(rows)), "",
                "private def db (i : ℕ) : SearchRow := (entry i).1",
                "private def routes (i j : ℕ) : List ℕ := (entry i).2[j]?.getD []",
                "private def guard (i j _k : ℕ) (E : EdgeList) : Bool :=",
                f"  shortcutOK E {distance} (routes i j)", "", JOIN, ""])
    counter = 0

    def verify(lo, hi):
        nonlocal counter
        name = f"batch{counter}"
        counter += 1
        if hi - lo <= 4:
            out.extend(["set_option maxRecDepth 100000 in", "set_option maxHeartbeats 0 in"])
            proof = "by decide +kernel"
        else:
            mid = (lo + hi) // 2
            a, b = verify(lo, mid), verify(mid, hi)
            proof = (f"join (P := fun i => guardedRowValid db guard {bound} i = true) "
                     f"(offset := {lo}) (left := {mid-lo}) (right := {hi-mid}) {a} {b}")
        out.extend([f"private theorem {name} : ∀ j : Fin {hi-lo}, "
                    f"guardedRowValid db guard {bound} ({lo}+j.val) = true :=", "  " + proof, ""])
        return name

    checked = verify(0, len(rows))
    root = data["root"]
    if isinstance(root, int):
        labels = list(range(distance + 1))
    else:
        labels, root = root["labels"], root["row"]
    out.extend([f"private theorem allRows (i : Fin {len(rows)}) : "
                f"guardedRowValid db guard {bound} i = true := by",
                f"  simpa using {checked} i", "",
                "set_option maxRecDepth 100000 in", "set_option maxHeartbeats 0 in",
                "theorem complete {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]",
                f"    {{a b : V}} (connected : G.Connected) (distance : G.dist a b = {distance})",
                f"    (cap : Fintype.card V ≤ {bound}) (floor : ∀ v, 2 ≤ G.degree v)",
                "    (ordinary : ∀ v, v ≠ a → v ≠ b → 3 ≤ G.degree v) : Dyadic G :=",
                f"  geodesic_conclude (total := {len(rows)}) (root := {root}) G connected (by decide) "
                "distance cap floor ordinary",
                f"    db routes {lean_list(labels)} (by decide) (by decide +kernel) allRows",
                "", f"end W402.Distance{distance}", ""])
    return "\n".join(out)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("certificate", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    args.output.write_text(render(json.loads(args.certificate.read_bytes())))
