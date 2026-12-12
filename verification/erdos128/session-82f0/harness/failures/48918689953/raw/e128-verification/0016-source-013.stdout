"""Emit the fixed compressed q-leaf3 data for the ordinary Compact checker.

Original graph/certificates: W9061604 and the attributed source at
cab699ae1168696a0bef6ff3be234429737df6b2. Session82f0 adds exact integer
encoding only. This script does not produce or claim a Lean acceptance.
"""
from pathlib import Path
from fractions import Fraction as F
from math import lcm
import hashlib
import importlib.util
import json

HERE = Path(__file__).resolve().parent
OWNED = HERE.parents[1]
REPO = OWNED.parents[2]
OUT = REPO / "lemmas/E128Session82f0/Compact"
PACKET = OWNED / "compression/alpha-3-8-sos-common-grid.json"
PACKET_SHA = "977f46ed716f665459aeb2e9f92d0bbd3fb72d6d2f933bd9067c45155be58e80"
SCALE, LEAF_INDEX = 40, 3


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def tab(xs):
    return "tab [" + ", ".join(map(str, xs)) + "]"


def signed(x):
    return str(x) if x >= 0 else "("+str(x)+")"


def dual(xs, rows):
    den = lcm(*(F(q).denominator for _, q in xs))
    mass = sum((F(q) for i, q in xs if i == 0), F(0))*den
    assert mass.denominator == 1 and den > 0
    terms = [[i-1, int(F(q)*den)] for i, q in xs if i and F(q)]
    assert all(0 <= i < len(rows) and q >= 0 for i, q in terms)
    return {"den": den, "mass": int(mass), "terms": terms}


def main():
    raw = PACKET.read_bytes()
    assert sha(raw) == PACKET_SHA
    packet = json.loads(raw)
    assert packet["alpha"] == "3/8" and packet["orientation"] == []
    reviewer = OWNED / "review/rational-squares/independent_square_review.py"
    assert sha(reviewer.read_bytes()) == "9531873a7a5d14d37080bc738e5e68a87b4ff290f1b7f9c9d5e44d807fc894af"
    spec = importlib.util.spec_from_file_location("independent_compact_graph", reviewer)
    m = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m)
    records = []

    def walk(node, path):
        if node[0] == "b":
            _, a, b, left, right = node
            walk(left, path+[(tuple(a), F(b))])
            walk(right, path+[(tuple(-x for x in a), -F(b))])
        else:
            assert node[0] == "q"
            records.append((node, path))

    walk(packet["tree"], [])
    node, path = records[LEAF_INDEX]
    products, halves, squares = node[1]
    assert len(path) == 7 and len(halves) == 7 and len(squares) == 4
    rows = [(tuple(-x for x in m.bits(mask)), -F(3, 8)) for mask in m.MAXIMAL]
    rows += [(tuple(int(v in m.HEAVY) for v in m.LABELS), F(1, 2))] + path
    assert len(rows) == 28
    betas = [int(SCALE*b) for a, b in rows]
    assert all(F(beta, SCALE) == b for beta, (_, b) in zip(betas, rows))
    adjacency = [[0]*13 for _ in range(13)]
    for i, j in m.EDGES:
        adjacency[i][j] = adjacency[j][i] = 1
    weights = [F(q) for i, j, q in products]+[F(q) for mask, p, q, lo, hi in halves]+[F(q) for a, q in squares]
    den = lcm(*(q.denominator for q in weights))
    encoded_products = [[i, j, int(F(q)*den)] for i, j, q in products]
    encoded_squares = [[a, int(F(q)*den)] for a, q in squares]
    encoded_halves = [{"mask": mask, "pivot": p, "weight": int(F(q)*den),
                       "low": dual(lo, rows), "high": dual(hi, rows)}
                      for mask, p, q, lo, hi in halves]
    assert den > 0 and sum(h["weight"] for h in encoded_halves) == den
    assert all(h["weight"] > 0 and not h["mask"] >> h["pivot"] & 1 for h in encoded_halves)

    def decode_dual(d):
        out = ([[0, str(F(d["mass"], d["den"]))]] if d["mass"] else [])
        out += [[i+1, str(F(q, d["den"]))] for i, q in d["terms"]]
        return sorted(out)

    decoded = ["q", [
        [[i, j, str(F(q, den))] for i, j, q in encoded_products],
        [[h["mask"], h["pivot"], str(F(h["weight"], den)),
          decode_dual(h["low"]), decode_dual(h["high"])] for h in encoded_halves],
        [[a, str(F(q, den))] for a, q in encoded_squares]]]
    assert decoded == node, "Integer encoding must round-trip every original leaf record exactly"
    decoded_rows = [(a, F(beta, SCALE)) for (a, _), beta in zip(rows, betas)]
    assert decoded_rows == rows and decoded_rows[-7:] == path
    canonical_original = json.dumps(node, separators=(",", ":")).encode()
    canonical_decoded = json.dumps(decoded, separators=(",", ":")).encode()
    assert canonical_original == canonical_decoded
    normals = [[SCALE*int(i == j) for j in range(13)] for i in range(13)]
    normals += [[SCALE*x-beta for x in a] for (a, _), beta in zip(rows, betas)]
    residual = [[2*SCALE*SCALE*den for _ in range(13)] for _ in range(13)]
    rational = [[F(1, 25) for _ in range(13)] for _ in range(13)]

    def subtract(weight, a, b, multiplier):
        for i in range(13):
            for j in range(13):
                residual[i][j] -= multiplier*weight*(a[i]*b[j]+a[j]*b[i])

    for (i, j, q), (_, _, integer_weight) in zip(products, encoded_products):
        assert 0 <= i <= j < len(normals) and integer_weight >= 0
        subtract(integer_weight, normals[i], normals[j], 25)
        m.subtract_scaled(rational, F(q), m.matrix_product(tuple(F(x, SCALE) for x in normals[i]), tuple(F(x, SCALE) for x in normals[j])))
    for (a, q), (_, integer_weight) in zip(squares, encoded_squares):
        assert integer_weight >= 0
        subtract(integer_weight, a, a, 25*SCALE*SCALE)
        m.subtract_scaled(rational, F(q), m.matrix_product(tuple(map(F, a)), tuple(map(F, a))))
    for original, h in zip(halves, encoded_halves):
        mask, p, q, lo, hi = original
        I = m.bits(mask)
        v = [I[i]*adjacency[p][i] for i in range(13)]
        for i in range(13):
            for j in range(13):
                energy2 = 2*adjacency[i][j]*I[i]*I[j]-2*I[i]*v[j]-2*v[i]*I[j]+v[i]+v[j]
                residual[i][j] -= 25*SCALE*SCALE*h["weight"]*energy2
        for d, target, threshold in [(h["low"], tuple(-x for x in I), -SCALE//2),
                                      (h["high"], tuple(I[i]+int(i == p) for i in range(13)), SCALE//2)]:
            coeff = [d["mass"]+sum(q*rows[k][0][i] for k, q in d["terms"]) for i in range(13)]
            bound = SCALE*d["mass"]+sum(q*betas[k] for k, q in d["terms"])
            assert all(d["den"]*t-c >= 0 for t, c in zip(target, coeff))
            assert bound-d["den"]*threshold >= 0
        forms = [m.EYE[i] if I[i] else m.ZERO for i in range(13)]
        forms[p] = tuple(F(1, 2)-x for x in I)
        for i, j in m.EDGES:
            m.subtract_scaled(rational, 2*F(q), m.matrix_product(forms[i], forms[j]))
    assert all(x >= 0 for row in residual for x in row)
    assert all(F(residual[i][j], 50*SCALE*SCALE*den) == rational[i][j] for i in range(13) for j in range(13))

    data = {"source_packet_sha256": PACKET_SHA, "source_commit": "cab699ae1168696a0bef6ff3be234429737df6b2",
            "selected_leaf": LEAF_INDEX, "alpha": "3/8", "scale": SCALE,
            "labels": list(m.LABELS), "heavy": sorted(m.HEAVY), "adjacency": adjacency,
            "rows": [[list(a), str(b)] for a, b in rows], "beta": betas,
            "actual_branch_rows": [[list(a), str(b)] for a, b in path],
            "grid": den, "products": encoded_products, "halves": encoded_halves,
            "squares": encoded_squares, "integer_matrix_residual": residual,
            "integer_matrix_equals_scaled_original_fraction_residual": True,
            "integer_encoding_roundtrip_exact": True,
            "original_and_decoded_leaf_canonical_sha256": sha(canonical_original),
            "all28_rows_and_seven_signed_branches_roundtrip_exact": True,
            "new_square_sign_assumptions": 0, "full_donor_proved": False, "lean_acceptance": False}
    (HERE / "leaf3-integer-data.json").write_bytes((json.dumps(data, sort_keys=True, indent=2)+"\n").encode())
    lines = ["import E128Session82f0.Compact.Certificate", "", "set_option autoImplicit false", "",
             "namespace E128Session82f0.Compact", "", "universe u",
             "def tab {α : Type u} (xs : List α) : Fin xs.length → α := fun i => xs.get i", "",
             "def leaf3Adj : IMat := "+tab(tab(row) for row in adjacency), "",
             "def leaf3Graph : Graph :=", "  { adj := leaf3Adj", "    symm := by decide +kernel", "    diag := by decide +kernel }", "",
             "def leaf3System : LinearSystem 28 :=", "  { row := "+tab(tab(map(signed, a)) for a, _ in rows),
             "    beta := "+tab(map(signed, betas))+" }", ""]
    for k, h in enumerate(encoded_halves):
        for part in ("low", "high"):
            d = h[part]
            lines += [f"def {part}{k} : Dual 28 :=", f"  {{ den := {d['den']}",
                      f"    massCoeff := {signed(d['mass'])}", f"    terms := {len(d['terms'])}",
                      "    row := "+tab(i for i, q in d["terms"]),
                      "    coeff := "+tab(q for i, q in d["terms"])+" }", ""]
    lines += ["def leaf3Data : Leaf 28 :=", f"  {{ den := {den}", f"    productCount := {len(products)}",
              "    products := "+tab(f"⟨{i}, {j}, {q}⟩" for i, j, q in encoded_products),
              f"    squareCount := {len(squares)}", "    squares := "+tab("⟨"+tab(map(signed, a))+f", {q}⟩" for a, q in encoded_squares),
              f"    halfCount := {len(halves)}", "    halves := "+tab(f"⟨⟨{h['mask']}, {h['pivot']}⟩, {h['weight']}, low{k}, high{k}⟩" for k, h in enumerate(encoded_halves))+" }", "",
              "/-- Closed integer evaluation only; no real-weight hypothesis is decided. -/",
              "theorem leaf3_checked : CheckLeaf leaf3System leaf3Graph leaf3Data := by", "  decide +kernel", "",
              "end E128Session82f0.Compact", ""]
    OUT.mkdir(parents=True, exist_ok=True)
    (OUT / "Data.lean").write_bytes("\n".join(lines).encode())
    defs_path = OWNED / "q-prototype-compressed/E128Session82f0/QPrototype/Definitions.lean"
    assert sha(defs_path.read_bytes()) == "75135c578ad3f57d22bd3fa9a5ef2b974e1f068065534691a450719ce7a5369a"
    qp = "E128Session82f0.QPrototype."
    original_facets = [qp+"f"+str(i) for i in range(21)]+[qp+"path"+str(i) for i in range(7)]
    unfolds = ["sourceFacet", "leaf3System", "LinearSystem.normal", "affine40", "tab", "lin", "mass",
               qp+"mass", "Fin.sum_univ_succ", "Fin.succ"]+original_facets
    case = ["import E128Session82f0.Compact.Data", "import E128Session82f0.QPrototype.Definitions", "",
            "set_option autoImplicit false", "", "namespace E128Session82f0.Compact", "",
            "/- This is only original q leaf3. The accepted Definitions module supplies",
            "the literal conditional contract; the accepted Cell proof is not imported. -/",
            "def sourceFacet (r : Fin 28) (w : W) : ℝ := "+tab(original_facets)+" r w", "",
            "theorem leaf3_mass_eq (w : W) : mass w = "+qp+"mass w := by",
            "  norm_num [mass, "+qp+"mass, Fin.sum_univ_succ, Fin.succ]; ring1!", "",
            "theorem leaf3_energy_eq (w : W) : energy leaf3Graph w = "+qp+"energy w := by",
            "  norm_num [energy, quad, leaf3Graph, leaf3Adj, tab, "+qp+"energy, Fin.sum_univ_succ, Fin.succ]; ring1!", "",
            "theorem leaf3_normal_eq (r : Fin 28) (w : W) :",
            "    lin (leaf3System.normal r) w = 40 * sourceFacet r w := by",
            "  fin_cases r <;> norm_num ["+", ".join(unfolds)+"] <;> ring1!", "",
            "theorem leaf3 (w : W) (hw : ∀ i, 0 ≤ w i)"]
    case += [f"    (h{i+13} : 0 ≤ {f} w)" for i, f in enumerate(original_facets)]
    case[-1] += " : "+qp+"Good w := by"
    case += ["  have hsource : ∀ r : Fin 28, 0 ≤ sourceFacet r w := by", "    intro r", "    fin_cases r"]
    case += [f"    · simpa [sourceFacet, tab] using h{i+13}" for i in range(28)]
    case += ["  have hs : leaf3System.Holds w := by", "    intro r", "    rw [leaf3_normal_eq]",
             "    exact mul_nonneg (by norm_num) (hsource r)",
             "  obtain ⟨t, hcap, hmass, henergy⟩ := leaf_sound leaf3System leaf3Graph leaf3Data leaf3_checked w hw hs",
             "  refine ⟨t, hcap, ?_, ?_⟩", "  · simpa only [leaf3_mass_eq] using hmass",
             "  · simpa only [leaf3_energy_eq, leaf3_mass_eq] using henergy", "",
             "end E128Session82f0.Compact", ""]
    (OUT / "Leaf3.lean").write_bytes("\n".join(case).encode())
    files = []
    sources = sorted(OUT.glob("*.lean")) + [REPO / "lemmas/E128Session82f0/CompactSelection.lean", defs_path]
    for path in sources:
        raw = path.read_bytes()
        module = ("E128Session82f0.QPrototype.Definitions" if path == defs_path else
                  ".".join(path.relative_to(REPO / "lemmas").with_suffix("").parts))
        files.append({"path": str(path.relative_to(REPO)), "module": module, "bytes": len(raw), "sha256": sha(raw)})
    report = {"status": "GENERATED_SORRY_FREE_SOURCE_NOT_COMPILED", "graph_vertices": 13,
              "undirected_edges": len(m.EDGES), "independent_rows": len(m.MAXIMAL),
              "branch_rows": 7, "constraint_rows": len(rows), "selected_leaf": LEAF_INDEX,
              "products": len(products), "halves": len(halves), "squares": len(squares), "scale": SCALE,
              "grid": den, "matrix_entries_exactly_checked": 169, "files": files,
              "total_lean_bytes": sum(f["bytes"] for f in files), "source_packet_sha256": PACKET_SHA,
              "generator_sha256": sha(Path(__file__).read_bytes()),
              "integer_data_sha256": sha((HERE / "leaf3-integer-data.json").read_bytes()),
              "integer_encoding_roundtrip_exact": True,
              "original_and_decoded_leaf_canonical_sha256": sha(canonical_original),
              "accepted_reference_run": 48909571684,
              "accepted_definitions_sha256": sha(defs_path.read_bytes()),
              "accepted_cell_proof_imported": False,
              "exported_theorem": "E128Session82f0.Compact.leaf3", "full_donor_proved": False,
              "lean_acceptance": False}
    report["branch_rows"] = 7
    (HERE / "generation-manifest.json").write_bytes((json.dumps(report, sort_keys=True, indent=2)+"\n").encode())
    print(json.dumps({k: v for k, v in report.items() if k != "files"}, sort_keys=True))


if __name__ == "__main__":
    main()
