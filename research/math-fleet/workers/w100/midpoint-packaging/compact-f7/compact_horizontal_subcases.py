"""Extract independently replayable parts of the fixed-direction argument."""
import argparse
from collections import defaultdict
import gzip
import hashlib
import json
from pathlib import Path
import re
import sys

PREFIX = "EuclideanMidpointRigidity."
GRADIENT = PREFIX + "LiftedSection.gradient_zero"
AMPLITUDE = PREFIX + "MidpointJetEquations.amplitude_constant"
AXIAL = PREFIX + "LiftedSection.stationary_field_along_axis"
STATIONARY_AXIS = PREFIX + "HorizontalPatch.fixed_stationary_axis"
INACTIVE_TWO = PREFIX + "HorizontalPatch.inactive_two"
MONO = PREFIX + "MidpointJetEquations.mono"
EXTRA = [MONO] + [PREFIX + s for s in [
    "K_neg_coeff", "K_sub_coeff", "amplitude_eq_of_unit_max", "LiftedSection.Maximizes", "LiftedSection.a"]]

SCALAR_LAW = """class ScalarJetAmplitude : Prop where
  constant : ∀ (n : ℕ) (U : Set (Space n)) (G : Space n → Cubic n),
    IsOpen U → IsPreconnected U → ContDiffOn ℝ ∞ G U → MidpointJetEquations U G →
    ∃ a : ℝ, ∀ p ∈ U, amplitude (G p) = a
"""

GRADIENT_PROOF = """
  obtain ⟨r, hr, sub⟩ := Metric.mem_nhds_iff.mp (S.isOpen.mem_nhds hp)
  obtain ⟨a, hc⟩ := ScalarJetAmplitude.constant d (Metric.ball p r) S.field
    Metric.isOpen_ball (convex_ball _ _).isPreconnected (S.smooth.mono sub) (S.equations.mono sub)
  have agree : S.a =ᶠ[𝓝 p] fun _ ↦ a := by
    filter_upwards [Metric.ball_mem_nhds p hr, hmax] with q hq hqmax
    have h := amplitude_eq_of_unit_max (S.unit q (sub hq)) (S.positive q (sub hq)).le hqmax rfl
    exact h.symm.trans (hc q hq)
  exact agree.gradient_eq.trans (gradient_fun_const p a)
"""

AMPLITUDE_PROOF = """
  exact ScalarJetAmplitude.constant d Ω C hΩ hconn hC hQ
"""

AXIAL_LAW = """class AxialStationarity : Prop where
  stationary : ∀ (n : ℕ) (R : LiftedSection n), (∀ q ∈ R.domain, R.Maximizes q) →
    (∀ q ∈ R.domain, Nonempty (OrientedEndpointChart R.field q)) →
    ∀ p ∈ R.domain, fderiv ℝ R.field p (R.axis p) = 0

"""

VARIANTS = [
    ("HorizontalPatchExistence", "exists_horizontal_patch", None),
    ("StationarityAlongRulings", "LiftedSection.stationary_field_along_axis", None),
    ("SecondOrderFromRulingStationarity", "HorizontalPatch.inactive_two", AXIAL),
    ("StationaryAxisFromSecondOrder", "HorizontalPatch.fixed_stationary_axis", INACTIVE_TWO),
    ("NonzeroFixedFromStationaryAxis", "HorizontalPatch.nonzero_fixed_directions", STATIONARY_AXIS),
]

def replace_once(source, original, replacement):
    if source.count(original) != 1:
        raise ValueError(f"Expected exactly one occurrence of {original}")
    return source.replace(original, replacement)

def dependents(rows, available, roots):
    affected = set(roots) & available
    while True:
        parents = {name for name in available if affected.intersection(rows[name]["dependencies"])}
        if parents <= affected:
            return affected
        affected.update(parents)

def adjust_hypothesis(source, cut, names):
    if cut == STATIONARY_AXIS:
        header = "(H : HorizontalPatch S) (hne : S.domain.Nonempty) :\n    ∃ p ∈ S.domain, ∃ r : ℝ, 0< r ∧ ball p r ⊆ S.domain ∧ ∃ z"
        required = """(H : HorizontalPatch S) (hne : S.domain.Nonempty)
    (axis : ∃ p ∈ S.domain, ∃ r : ℝ, 0 < r ∧ Metric.ball p r ⊆ S.domain ∧
      ∀ x ∈ Metric.ball p r, fderiv ℝ S.field x (S.idempotent p) = 0) :
    ∃ p ∈ S.domain, ∃ r : ℝ, 0< r ∧ ball p r ⊆ S.domain ∧ ∃ z"""
        source = replace_once(source, header, required)
        return replace_once(source, ":= H.fixed_stationary_axis hne", ":= axis")
    if cut == INACTIVE_TWO:
        predicate, = [name for name in names if name.endswith(".InactiveThrough")]
        arg = f"(initial : {predicate} S 2)"
        header = "theorem HorizontalPatch.fixed_stationary_axis [ScalarJetAmplitude] {S : LiftedSection d} (H : HorizontalPatch S) (hne : S.domain.Nonempty)"
        source = replace_once(source, header+" :", header+" "+arg+" :")
        header = "theorem osculation [ScalarJetAmplitude]"
        source = replace_once(source, header+" {p", header+" "+arg+" {p")
        source = replace_once(source, "H.all_inactive H.inactive_two", "H.all_inactive initial")
        return replace_once(source, "H.osculation (hU hx) xs", "H.osculation initial (hU hx) xs")
    return source

def make_slice(lines, modules, rows, command_nodes, declaration, root, cut):
    seen = set()
    todo = [root, *EXTRA]
    while todo:
        at = todo.pop()
        if at in seen or at not in rows:
            continue
        seen.add(at)
        if at not in {GRADIENT, AMPLITUDE, cut}:
            todo.extend(rows[at]["dependencies"])
    scalar = dependents(rows, seen, [AMPLITUDE, GRADIENT])
    axial = dependents(rows, seen, [AXIAL]) if cut == AXIAL else set()
    known, kept, uses_scalar, uses_axial = [defaultdict(set) for _ in range(4)]
    for full, row in rows.items():
        short = re.sub(r"^_private\..*?\.\d+\.", "", full)
        unit = row["module"]
        known[unit].add(short)
        for available, target in [(seen, kept), (scalar, uses_scalar), (axial, uses_axial)]:
            if full in available:
                target[unit].add(short)
    chunks = lines[:modules[0]["start"]-1]
    for span in modules:
        unit = span["module"]
        if unit not in kept:
            continue
        fragment = "".join(lines[span["start"]-1:span["end"]])
        body, nodes = command_nodes(unit, fragment)
        for node in reversed(nodes):
            ident = node.name
            required = ident in kept[unit] or any(x.startswith(ident+".") for x in kept[unit])
            if (ident == cut and cut in {INACTIVE_TWO, STATIONARY_AXIS}) or (ident in known[unit] and not required):
                del body[node.start:node.end]
            elif ident in uses_scalar[unit] or ident in uses_axial[unit]:
                text = node.text
                match = declaration.match(text)
                assert match and node.kind in {"theorem","lemma","def"}
                binders = " [ScalarJetAmplitude]" if ident in uses_scalar[unit] else ""
                if ident in uses_axial[unit]:
                    binders += " [EuclideanMidpointRigidity.LiftedSection.AxialStationarity]"
                text = text[:match.end()] + binders + text[match.end():]
                if ident in {GRADIENT, AMPLITUDE}:
                    signature, delimiter, _ = text.partition(":= by")
                    assert delimiter
                    proof = GRADIENT_PROOF if ident == GRADIENT else AMPLITUDE_PROOF
                    text = signature + delimiter + proof + "\n"
                if ident == AXIAL and cut == AXIAL:
                    signature, delimiter, _ = text.partition(":= by")
                    assert delimiter
                    text = AXIAL_LAW+signature+delimiter+"\n  exact AxialStationarity.stationary d S hm hc p hp\n\n"
                start = next(i for i in range(node.start, node.end) if declaration.match(body[i]))
                body[start:node.end] = [text]
            elif ident == MONO:
                body[node.end:node.end] = [SCALAR_LAW, "\n"]
        chunks.extend(["".join(body), "\n"])
    result = adjust_hypothesis("".join(chunks), cut, rows)
    result = result.replace("FiniteDimensional.complete (𝕜 := ℝ)", "FiniteDimensional.complete ℝ (Cubic d)")
    result = result.replace("theorem amplitude_constant (hconn : IsPreconnected S.domain)",
                            "theorem amplitude_constant [ScalarJetAmplitude] (hconn : IsPreconnected S.domain)")
    result += "\n#print axioms " + root + "\n"
    return result.encode(), len(seen), len(kept)

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ["source","ranges","trace","packaging","output"]:
        parser.add_argument("--"+name, required=True, type=Path)
    args = parser.parse_args()
    source = args.source.read_bytes()
    assert hashlib.sha256(source).hexdigest() == "d9e1a10605d4cb0739713ec60be6aec48caf1e33eadf636eadd1cc26ca6e99a8"
    with gzip.open(args.trace, "rt") as stream:
        rows = {r["name"]:r for r in map(json.loads, stream)}
    modules = json.loads(args.ranges.read_bytes())["modules"]
    if isinstance(modules[0], list):
        modules = [dict(module=m, start=b, end=e) for m,b,e in modules]
    sys.path.insert(0,str(args.packaging.resolve()))
    from source_graph import command_nodes, DECL
    args.output.mkdir(parents=True,exist_ok=True)
    lines = source.decode().splitlines(keepends=True)
    for name, suffix, cut in VARIANTS:
        data, nodes, count = make_slice(lines, modules, rows, command_nodes, DECL, PREFIX+suffix, cut)
        (args.output/(name+".lean")).write_bytes(data)
        print(json.dumps(dict(file=name+".lean",root=PREFIX+suffix,scalar_amplitude_law=True,additional_assumption=cut,
                              nodes=nodes,modules=count,utf8_bytes=len(data),sha256=hashlib.sha256(data).hexdigest())))

if __name__ == "__main__":
    main()
