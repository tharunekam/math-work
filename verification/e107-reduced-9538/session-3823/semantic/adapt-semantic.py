#!/usr/bin/env python3
"""Reproduce the source-only semantic projection onto the shared numeric core.

This script does not establish acceptance. Compilation and independent kernel
replay are recorded separately by verify-module.py. Original input bytes remain
unchanged under inputs/ and their Git identities are in inputs/manifest.json.
"""
from pathlib import Path
import hashlib
import json

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
INPUT = HERE / "inputs"
GEN = INPUT / "conditional/generated"
OUT = ROOT / "lemmas/E107SemanticAssembly3823"


def section(text, start, end):
    assert text.count(start) == 1, start
    a = text.index(start)
    assert end in text[a:], end
    b = text.index(end, a)
    return text[a:b]


def digest(text):
    return hashlib.sha256(text.encode()).hexdigest()


HEADER = """/-!
Session sess-20261211-2010-3823: semantic assembly over the original E107 data.
The original geometric obstruction (2d45c8d2546aa171), registered parent,
certificate and solver authors, b95b/a639 numeric work, exact classification,
and verified conditional projection retain their authorship. Exact unchanged
inputs and the mechanically selected source spans are recorded in
verification/e107-reduced-9538/session-3823/semantic/.

This is an Init-only local semantic projection, not a canonical-import or
official stock-checker acceptance. No case-bank completeness is assumed except
as the explicit hypothesis of the final conditional theorem.
-/

"""

# Bind every reused original file to its saved Git/source manifest and every
# generated projection to the previously archived conditional receipt.
input_manifest = json.loads((INPUT / "manifest.json").read_text())
for item in input_manifest["files"]:
    data = (INPUT / item["copy"]).read_bytes()
    assert len(data) == item["bytes"]
    assert hashlib.sha256(data).hexdigest() == item["sha256"], item["copy"]
    blob = b"blob " + str(len(data)).encode() + b"\0" + data
    assert hashlib.sha1(blob).hexdigest() == item["git_blob"], item["copy"]
conditional_receipt = json.loads((INPUT / "conditional/receipt.json").read_text())
for name in ["E107IntegratedReadIndex", "CoreAtomValue", "CoreRows", "CoreTraceAndFleet"]:
    data = (GEN / (name + ".lean")).read_bytes()
    assert hashlib.sha256(data).hexdigest() == conditional_receipt["modules"][name]["source_sha256"]

integrated = (GEN / "E107IntegratedReadIndex.lean").read_text()
atom_value = (GEN / "CoreAtomValue.lean").read_text()
core_rows = (GEN / "CoreRows.lean").read_text()
trace = (GEN / "CoreTraceAndFleet.lean").read_text()
chunk = (INPUT / "ChunkCore.lean").read_text()
classification = (INPUT / "ExactClassify.lean").read_text()
hosted = (INPUT / "HostedProof.lean").read_text()
copy = (INPUT / "CopyCore.lean").read_text()

checks = []


def same_shared(label, original, shared):
    normalized = original.replace("private ", "").strip()
    assert normalized == shared.replace("private ", "").strip(), label
    checks.append({"declarations": label, "normalized_sha256": digest(normalized),
                   "comparison": "exact after removing original private modifiers"})


same_shared("Point",
    section(integrated, "abbrev Point :=", "end OMA.E107ReachBridge"),
    section(chunk, "abbrev Point :=", "end OMA.E107ReachBridge"))
same_shared("Atom",
    section(integrated, "inductive Atom where", "private def entries"),
    section(chunk, "inductive Atom where", "def pairs"))
same_shared("pairs/triples/lexTriple/shortChainId/endpointId/Atom.index",
    section(integrated, "private def pairs", "def Atom.OK"),
    section(chunk, "def pairs", "inductive Row"))
same_shared("Row/Lit/chainAtom/Row.lits",
    section(core_rows, "private inductive Row", "private def Row.ready"),
    section(chunk, "inductive Row", "def points"))
same_shared("points/afterP/gap/quadRows/chainRows/fiveRows/rows",
    section(core_rows, "private def points", "private def Row.bounds"),
    section(chunk, "def points", "def literalMask"))
same_shared("literalMask/encode",
    section(core_rows, "private def literalMask", "private theorem literal_hold"),
    section(chunk, "def literalMask", "def base"))
same_shared("base/raw",
    section(core_rows, "def base : Array Clause", "theorem valid_of_rows"),
    section(chunk, "def base : Array Clause", "-- Public count observations"))
same_shared("chooseFrom",
    section(trace, "private def chooseFrom", "private theorem chooseFrom_mem"),
    section(chunk, "def chooseFrom", "def select"))
same_shared("select",
    section(trace, "def select (mask", "theorem all_selected {"),
    section(chunk, "def select (mask", "end E107VerifiedSelection"))

original_words = section(classification, "private def validWords", "private def choicesFor")
copy_words = section(copy, "private def validWords", "def unitsAt")
same_shared("ordered validWords", original_words, copy_words)
original_units = section(classification, "private def unitsAt", "private def declared")
copy_units = section(copy, "def unitsAt", "def Refuted")
same_shared("unitsAt", original_units, copy_units)

atoms = (
    "import lemmas.E107SemanticAssembly3823.SemanticRowsBridge\n\n" + HEADER +
    "namespace OMA.E107ReachCNF\nopen OMA.E107ReachBridge\n\n" +
    section(integrated, "private def entries", "private def pairs") +
    section(integrated, "def Atom.OK", "end OMA.E107ReachCNF") +
    "\n" + section(atom_value, "noncomputable def Atom.value", "end OMA.E107ReachCNF") +
    "#print axioms lookup_value\nend OMA.E107ReachCNF\n"
)

rows = (
    "import lemmas.E107SemanticAssembly3823.SemanticAtoms\nimport BoundCore\n\n" + HEADER +
    "namespace OMA.E107ReachCNF\nopen OMA.E107ReachBridge\nopen Fleet107\n\n" +
    section(core_rows, "private def Row.ready", "private def points") +
    section(core_rows, "private def Row.bounds", "private def literalMask") +
    section(core_rows, "private theorem literal_hold", "def base : Array Clause") +
    section(core_rows, "theorem valid_of_rows", "end OMA.E107ReachCNF") +
    "#print axioms valid_of_rows\n#print axioms target_of_invalid_base\n"
    "end OMA.E107ReachCNF\n"
)

units = (
    "import BoundCore\n\n" + HEADER +
    "namespace OMA.E107TraceSolver\nopen Fleet107\n\n" +
    section(trace, "def code (i : Nat)", "end OMA.E107TraceSolver") +
    "#print axioms valid_more\nend OMA.E107TraceSolver\n\n"
    "namespace E107VerifiedSelection\n\n" +
    section(trace, "private theorem chooseFrom_mem", "/-- Retain exactly") +
    section(trace, "theorem all_selected {", "end E107VerifiedSelection") +
    section(trace, "theorem all_selected_append", "\nend E107VerifiedSelection\n",) +
    "#print axioms all_selected_append\nend E107VerifiedSelection\n"
)

classification_body = classification.removeprefix("import Init\n")
assert classification_body.endswith("end OMA.E107CompactProof\n")
classification_body = classification_body.removesuffix("end OMA.E107CompactProof\n")
assembly = (
    "import lemmas.E107SemanticAssembly3823.SemanticRows\n"
    "import lemmas.E107SemanticAssembly3823.SemanticUnits\nimport CopyCore\n\n" + HEADER +
    classification_body + "\n"
    "open OMA.E107ReachBridge OMA.E107ReachCNF OMA.E107TraceSolver Fleet107\n\n" +
    section(hosted, "private def fromTable", "private def Allowed") +
    section(hosted, "private theorem noThree", "private def selectedMask") +
    """
/-- The original ordered case units agree definitionally with the verified bank. -/
private theorem unitsAt_eq_copy (i : Nat) : unitsAt i = E107Copy91.unitsAt i := by
  rfl

/-- Every table satisfying the row laws realizes one of the original 990 cases. -/
theorem rows_false_of_all_refuted
    (allCases : ∀ i : Fin 990, E107Copy91.Refuted i.val)
    (h : Table) (L : RowLaws h) : False := by
  let b := fromTable h
  obtain ⟨bound, eq⟩ := classify b (allowed h L)
  let i : Fin 990 := ⟨choicesFor b, bound⟩
  apply allCases i (valuation h)
  change Valid (valuation h) (caseDB selectedBase (E107Copy91.unitsAt (choicesFor b)))
  rw [← unitsAt_eq_copy, eq]
  exact E107VerifiedSelection.all_selected_append (table_units h L) selectedMask

#print axioms unitsAt_eq_copy
#print axioms rows_false_of_all_refuted
end OMA.E107CompactProof

namespace E107SemanticAssembly3823

/-- Semantic assembly with the complete case bank as an explicit hypothesis. -/
theorem rows_false_of_all_refuted
    (allCases : ∀ i : Fin 990, E107Copy91.Refuted i.val) :
    ∀ h : OMA.E107ReachBridge.Table, OMA.E107ReachBridge.RowLaws h → False :=
  OMA.E107CompactProof.rows_false_of_all_refuted allCases

/-- Apply the original literal-H2 geometry adapter to semantic case refutations. -/
theorem registered_H2_of_all_refuted
    (allCases : ∀ i : Fin 990, E107Copy91.Refuted i.val) :
    OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1.H2 :=
  OMA.E107ReachBridge.target_of_rows (rows_false_of_all_refuted allCases)

#print axioms rows_false_of_all_refuted
#print axioms registered_H2_of_all_refuted
end E107SemanticAssembly3823
"""
)

files = {"SemanticAtoms.lean": atoms, "SemanticRows.lean": rows,
         "SemanticUnits.lean": units, "SemanticAssembly.lean": assembly}
for name, text in files.items():
    (OUT / name).write_text(text)

report = {
    "session_id": "sess-20261211-2010-3823",
    "status": "source adaptation only; no acceptance claim",
    "verification_scope": "Init-only local projection; no canonical import or official stock checker",
    "shared_definition_checks": checks,
    "adaptations": [
        "Reuse shared ChunkCore definitions exactly, replacing original private duplicates only.",
        "Reuse integrated exact atom index proof and original valuation proof unchanged.",
        "Reuse previously verified Init-only row-proof projection unchanged over shared definitions.",
        "Reuse original unit-literal and selection semantics over shared BoundCore/ChunkCore.",
        "Reuse entire exact classification excluding only original Init import and final namespace close.",
        "Append original fromTable/noThree/noFour/allowed/table_units proof bodies unchanged.",
        "Add explicit unitsAt definitional equality and conditional semantic assembly; no Boolean-dispatch premise."
    ],
    "outputs": [{"path": str((OUT / name).relative_to(ROOT)),
                 "bytes": len(text.encode()), "sha256": digest(text)}
                for name, text in files.items()]
}
(HERE / "semantic-adaptation.json").write_text(json.dumps(report, indent=2) + "\n")
print(json.dumps(report, indent=2))
