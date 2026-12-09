#!/usr/bin/env python3
"""Assemble the existing Perkel certificate without changing its proposition.

The statement contains definitions and fixed stock tables only. All witness
data, all geometric certificates, and all named proofs stay in the proof file.
This prepares review artifacts; it does not publish or clear filing priority.
"""
from pathlib import Path
import hashlib
import json
import re

ROOT = Path(__file__).resolve().parents[1]
SRC = ROOT / "lean"
OUT = ROOT / "submission"
MODULES = [
    "GoldenCertificate", "ConvexCertificate", "PolytopeCertificate", "RawData",
    "ModelCertificate", "ProjectionsData", "ProjectionCertificate",
    "ProjectionChecks", "IncidentCertificate", "IncidentChecks", "SourceChecks",
    "FinalCertificate",
]
sources = {name: (SRC / (name + ".lean")).read_text() for name in MODULES}


def split_once(text, marker):
    if text.count(marker) != 1:
        raise ValueError(f"expected one exact boundary: {marker!r}")
    return text.split(marker, 1)


def between(text, start, end):
    _, rest = split_once(text, start)
    chosen, _ = split_once(rest, end)
    return start + chosen


def without_imports(text):
    return re.sub(r"^import [^\n]+\n", "", text, flags=re.M).strip() + "\n"


def scope_module_options(text):
    """Preserve each module's resource options on its individual declarations."""
    pattern = r"^set_option ([\w.]+) ([0-9]+)[ \t]*$"
    settings = re.findall(pattern, text, flags=re.M)
    if not settings:
        return text
    text = re.sub(pattern, "", text, flags=re.M)
    prefix = "".join(f"set_option {name} {value} in\n" for name, value in settings)
    heads = re.compile(r"^(?:@\[[^\n]*\][ \t]*)?(?:(?:private|protected|noncomputable)[ \t]+)*"
                       r"(?:theorem|lemma|def|abbrev|instance|structure)\b", re.M)
    starts = []
    for match in heads.finditer(text):
        start = match.start()
        comment = text.rfind("/--", 0, start)
        close = text.rfind("-/", 0, start)
        if comment >= 0 and close >= comment and not text[close + 2:start].strip():
            start = comment
        starts.append(start)
    for start in sorted(set(starts), reverse=True):
        text = text[:start] + prefix + text[start:]
    return text


def serialize_incident_leaves(text):
    """Keep the checked leaf terms while elaborating their tactics in order.

    A proof-valued definition has the identical proposition and proof body.
    This avoids queuing all expensive finite tactics at once in the assembled
    file. Every resulting declaration still receives normal kernel checking.
    """
    pattern = re.compile(r"^private theorem ((attachment|incident|coverage)_[0-9]+)(?=\s*:)", re.M)
    matches = list(pattern.finditer(text))
    counts = {kind: sum(m.group(2) == kind for m in matches)
              for kind in ("attachment", "incident", "coverage")}
    if counts != {"attachment": 43, "incident": 107, "coverage": 43}:
        raise ValueError(f"incident finite leaf boundaries changed: {counts}")
    if len({m.group(1) for m in matches}) != 193:
        raise ValueError("incident finite leaf names are not unique")
    return pattern.sub(lambda m: "private def " + m.group(1), text)


def budget_world_mesh_literal(text):
    """Elaborate the exact large literal within its measured local budget.

    In the assembled import context, synthesizing pending metavariables for
    the 2,502-vertex literal exceeds Lean's default 200,000 heartbeats. This
    changes only the declaration's elaboration budget, not its value.
    """
    marker = "noncomputable def worldMeshes : Array (List GVec) :=\n"
    if text.count(marker) != 1:
        raise ValueError("the frozen world-mesh declaration boundary changed")
    return text.replace(marker, "set_option maxHeartbeats 2000000 in\n" + marker, 1)


gold = sources["GoldenCertificate"]
gold_base = between(gold, "structure Golden where", "@[simp] theorem eval_zero")
gold_sign = between(gold, "def Positive (x : Golden)", "def Nonnegative (x : Golden)")
gold_eval_proofs = between(gold, "@[simp] theorem eval_zero", "/-- A complete integer sign test")
gold_tail = between(gold, "def Nonnegative (x : Golden)", "end Golden")
statement_gold = "namespace PerkelCertificate\n\n" + gold_base + gold_sign + "end Golden\n\nend PerkelCertificate\n"
proof_gold = "namespace PerkelCertificate.Golden\n\n" + gold_eval_proofs + gold_tail + "end PerkelCertificate.Golden\n"

poly = sources["PolytopeCertificate"]
poly_base = between(poly, "structure GVec where", "noncomputable def linear (n : GVec)")
poly_hull = between(poly, "def points (vs : List GVec)", "def value (n : GVec)")
statement_poly = "namespace PerkelCertificate\n\n" + poly_base + "end GVec\n\n" + poly_hull + "end PerkelCertificate\n"
poly_linear = between(poly, "noncomputable def linear (n : GVec)", "end GVec")
poly_tail = between(poly, "def value (n : GVec)", "end PerkelCertificate")
proof_poly = "namespace PerkelCertificate\n\nnamespace GVec\n\n" + poly_linear + "end GVec\n\n" + poly_tail + "end PerkelCertificate\n"

data = sources["RawData"]
data_tables = between(data, "structure GMat where", "noncomputable def nodeCoords")
names_block = between(data_tables, "noncomputable def familyNames", "noncomputable def familyData")
names = re.findall(r'"([a-z]+)"', names_block)
if len(names) != 19:
    raise ValueError("the frozen source catalogue must contain exactly 19 named families")
char_names = ["String.ofList [" + ",".join(repr(c) for c in name) + "]" for name in names]
encoded_names = "noncomputable def familyNames : Array String :=\n  #[" + ",".join(char_names) + "]\n\n"
data_tables = data_tables.replace(names_block, encoded_names, 1)
data_witness = between(data, "noncomputable def nodeCoords", "\nend\n\nend PerkelCertificate.Data")
statement_data = "namespace PerkelCertificate.Data\n\nnoncomputable section\n\n" + data_tables + "end\n\nend PerkelCertificate.Data\n"
proof_data = "namespace PerkelCertificate.Data\n\nnoncomputable section\n\n" + data_witness + "end\n\nend PerkelCertificate.Data\n"

model = without_imports(sources["ModelCertificate"])
witness = between(model, "noncomputable def witness : Model", "/-- Coordinates are in eighths")
factor_checks = between(model, "noncomputable def factorCertificate", "noncomputable def translateTwice")
rod_checks = between(model, "noncomputable def RodCertified", "noncomputable def RodValid")
rod_sound = between(model, "theorem rodCertified_sound", "noncomputable def GeometryValid")
statement_model = model
for block in [witness, factor_checks, rod_checks, rod_sound]:
    if statement_model.count(block) != 1:
        raise ValueError("model boundary changed during assembly")
    statement_model = statement_model.replace(block, "", 1)
proof_model = ("namespace PerkelCertificate\n\nnoncomputable section\n\n" +
               witness + factor_checks + rod_checks + rod_sound +
               "end\n\nend PerkelCertificate\n")

final = without_imports(sources["FinalCertificate"])
lattice = between(final, "def GoldenLattice (m : Model)", "theorem goldenLattice_witness")
statement_lattice = "namespace PerkelCertificate\n\n" + lattice + "end PerkelCertificate\n"
proof_final = final.replace(lattice, "", 1)

external_imports = []
for name in MODULES:
    for line in sources[name].splitlines():
        if line.startswith("import Mathlib") and line not in external_imports:
            external_imports.append(line)
if not external_imports or "import Mathlib" in external_imports:
    raise ValueError("use the explicitly checked minimal Mathlib imports")

header = """/-!
# A crossing-free Perkel graph using stock vZome pieces

Source: https://math.stackexchange.com/questions/69180/can-the-57-cell-be-made-in-vzome-without-strut-crossings
Graph identification: https://aeb.win.tue.nl/graphs/Perkel.html
Fixed geometry: https://gist.github.com/vorth/b6294348ebfb7846d7cbe29f1ec38b9f
Credit: @tharunekam; construction and original certificate by the W06 research team.

The model has the exact Perkel incidence relation on 57 distinct connectors and
171 straight struts. The fixed catalogue uses named golden-field directions
from the question's vZome model, with stock solid connector and strut meshes.
Coordinates and source tables are scaled by eight to use integer golden pairs.
Nonincident occupied convex hulls are disjoint. Each attachment equals its
entire socket face; incident struts meet only within their common connector.

The mesh table is the maintainer's 2018 export, independently matched against
stock vZome core 0.14.0. Byte identity with the 2011 beta-78 renderer is
not asserted. The accompanying native model uses standard short/supershort
temporary pieces and ordinary JoinPoints, as documented in the review packet.
This proposed translation awaits source review. An earlier signed submission
has filing priority; assembly of these artifacts does not authorize publication.
-/\n"""
statement = ("\n".join(external_imports) + "\n\n" + header +
             "\nnamespace OMA.S_mse_69180\n\n" + statement_gold + "\n" +
             statement_poly + "\n" + statement_data + "\n" + statement_model +
             "\n" + statement_lattice +
             "\ntheorem main : ∃ m : PerkelCertificate.Model,\n" +
             "    PerkelCertificate.GoldenLattice m ∧ PerkelCertificate.Combinatorial m ∧\n" +
             "    PerkelCertificate.GeometryValid m ∧\n" +
             "    PerkelCertificate.SolidSafe m := by sorry\n\nend OMA.S_mse_69180\n")
parts = dict(sources)
parts.update(GoldenCertificate=proof_gold, PolytopeCertificate=proof_poly,
             RawData=budget_world_mesh_literal(proof_data), ModelCertificate=proof_model, FinalCertificate=proof_final,
             IncidentChecks=serialize_incident_leaves(sources["IncidentChecks"]))
proof = ("import OMAStatements.S_mse_69180\n" + "\n".join(external_imports) +
         "\n\n/-! Complete finite construction from the W06 checkpoint.\n" +
         "Every certificate comparison is reduced by Lean's kernel.\n" +
         "Publication is held for reconciliation of earlier receipts 13067 and 13068. -/\n\n" +
         "namespace OMA.S_mse_69180\n\n" +
         "\n".join("/- Component: " + name + " -/\n" + scope_module_options(without_imports(parts[name])) for name in MODULES) +
         "\nend OMA.S_mse_69180\n\n" +
         "theorem OMA.solution : type_of% @OMA.S_mse_69180.main := by\n" +
         "  exact OMA.S_mse_69180.PerkelCertificate.exists_perkel_model\n")

assert len(re.findall(r"\btheorem\b", statement)) == 1
assert len(re.findall(r"\bsorry\b", statement)) == 1
assert not re.search(r"\b(sorry|admit|axiom|native_decide|unsafe)\b", proof)
manifest = {"publication_status": "held_for_earlier_signed_submission", "modules": {}, "artifacts": {},
            "packaging_transforms": ["fixed catalogue strings encoded as equal String.ofList character lists",
                "module resource options scoped to each original declaration",
                "the unchanged world-mesh literal has a declaration-local elaboration budget of 2000000 heartbeats",
                "exactly 193 closed incident certificate leaves emitted as proof-valued private definitions, preserving names, types and proof bodies",
                "definitions separated from witness data and all theorem proofs",
                "all declarations nested in OMA.S_mse_69180"]}
for name, contents in sources.items():
    manifest["modules"][name] = hashlib.sha256(contents.encode()).hexdigest()
for rel, contents in [("statements/mse-69180.lean", statement), ("proofs/mse-69180.lean", proof)]:
    raw = contents.encode()
    if len(raw) > 524288:
        raise ValueError(f"{rel} exceeds official byte limit")
    file = OUT / rel
    file.parent.mkdir(parents=True, exist_ok=True)
    file.write_bytes(raw)
    manifest["artifacts"][rel] = {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
        "git_blob": hashlib.sha1(f"blob {len(raw)}\0".encode() + raw).hexdigest()}
(OUT / "assembly-manifest.json").write_text(json.dumps(manifest, indent=2) + "\n")
print(json.dumps(manifest["artifacts"], indent=2))
