"""Generate bounded kernel reductions and compose them using Pascal's recurrence."""
import argparse
import itertools
import json
import math
import pathlib


def labels(values):
    return "[" + ", ".join(map(str, values)) + "]"


def orient(points, a, b, c):
    x, y = points[a]
    u, v = points[b]
    s, t = points[c]
    return (u - x) * (t - y) - (v - y) * (s - x)


def write(root, name, imports, body):
    (root / (name + ".lean")).write_text(
        "".join("import " + item + "\n" for item in imports)
        + "\nnamespace W126Planar\n\n"
        + "set_option maxRecDepth 50000\nset_option maxHeartbeats 8000000\n\n"
        + body + "\nend W126Planar\n"
    )


def split_cases(family, prop, n, limit):
    """Emit a proof for each bounded leaf, then propositional joins between them."""
    declarations = []
    row = f"row{family}{prop}"
    def go(prefix, start, need):
        size = math.comb(15 - start, need)
        fn = row if not prefix else "(fun xs => " + row + " (" + " :: ".join(list(map(str, prefix)) + ["xs"]) + "))"
        suffix = labels(range(start, 15))
        if size <= limit:
            term = "by unfold Covers; decide +kernel"
        else:
            first = go(prefix + [start], start + 1, need - 1)
            rest = go(prefix, start + 1, need)
            term = f"coversCons {first} {rest}"
        name = f"subset{family}{prop}{len(declarations)}"
        declarations.append(f"theorem {name} : Covers {fn} {need} {suffix} := {term}\n")
        return name
    root = go([], 0, n)
    return declarations, root


def build(directory, families):
    all_modules = []
    for i, family in enumerate(families):
        points = family["points"]
        negative = next(s for s in itertools.combinations(range(15), 5)
                        if all(orient(points, *triple) < 0 for triple in itertools.combinations(s, 3)))
        base = f"Points{i}"
        coords = "[" + ", ".join(f"({x}, {y})" for x, y in points) + "]"
        name = f"points{i}"
        body = f"def {name} (v : Vertex) : Int × Int :=\n  ({coords} : List (Int × Int)).getD v.val (0, 0)\n\n"
        body += f"theorem ordered{i} : (List.finRange 15).Pairwise (fun a b => ({name} a).1 < ({name} b).1) := by decide +kernel\n\n"
        body += f"theorem negative{i} : NegativeFive {name} := by\n  refine ⟨{labels(negative)}, ?_, rfl, ?_⟩ <;> decide +kernel\n\n"
        properties = [
            ("General", 3, 64, f"regularRow {name}"),
            ("Packet", 4, 48, f"packetRow {name}"),
            ("Positive", 5, 64, f"fun xs => !chain (positive {name}) true xs"),
            ("Negative", 6, 64, f"fun xs => !chain (positive {name}) false xs"),
            ("Joins", 2, 1, f"joinedRow {name}"),
            ("Hull", 6, 12, f"interiorRow {name}"),
        ]
        for prop, _, _, expr in properties:
            body += f"def row{i}{prop} : List Vertex → Bool := {expr}\n"
        write(directory, base, ["PlanarDeck"], body)
        modules = [base]
        finals = []
        roots = []
        for prop, n, limit, _ in properties:
            decls, root = split_cases(i, prop, n, limit)
            parents = [base]
            for batch, start in enumerate(range(0, len(decls), 36)):
                mod = f"F{i}{prop}Part{batch}"
                write(directory, mod, parents, "\n".join(decls[start:start + 36]))
                modules.append(mod)
                parents = [mod]
            roots.append(root)
            finals += parents
        family_module = f"Family{i}"
        gp, packet, pos, six, joined, hull = roots
        body = f"theorem realized{i} : Realizes {name} :=\n  realize ordered{i} {gp} {packet} {pos} negative{i} {six} {joined}\n\n"
        body += f"theorem nonconvex{i} : NoConvexSix {name} := allInterior {hull}\n"
        write(directory, family_module, finals, body)
        all_modules.append(modules + [family_module])
    body = """def pointsFor (hole : Fin 16) : Points :=
  if hole.val < 6 then points0 else if hole.val = 6 then points1
  else if hole.val < 10 then points2 else points3

theorem correctPins : (List.finRange 16).all (fun h => survivingSigns (pointsFor h) h) = true := by
  decide +kernel

theorem sharpOnEveryLabel (hole : Fin 16) :
    ∃ p : Points, Realizes p ∧ NoConvexSix p ∧ survivingSigns p hole = true := by
  refine ⟨pointsFor hole, ?_, ?_, List.all_eq_true.mp correctPins hole (List.mem_finRange hole)⟩
  · unfold pointsFor
    split
    · exact realized0
    · split
      · exact realized1
      · split
        · exact realized2
        · exact realized3
  · unfold pointsFor
    split
    · exact nonconvex0
    · split
      · exact nonconvex1
      · split
        · exact nonconvex2
        · exact nonconvex3

#print axioms sharpOnEveryLabel
"""
    write(directory, "Sharpness", [f"Family{i}" for i in range(4)], body)
    return ["PlanarSupport", "TriangleBridge", "PlanarDeck"] + sum(all_modules, []) + ["Sharpness"]


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("witnesses", type=pathlib.Path)
    parser.add_argument("output", type=pathlib.Path)
    args = parser.parse_args()
    args.output.mkdir(parents=True, exist_ok=True)
    families = json.loads(args.witnesses.read_text())
    order = build(args.output, families)
    (args.output / "order.txt").write_text("\n".join(order) + "\n")

