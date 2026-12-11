#!/usr/bin/env python3
"""Source-complete conditional semantic R2 package, session 3823.

This prepares sources only. It does not run Lean, the official checker, git
mutations, or network requests. Original sources are read from immutable Git
objects; the transformation manifest describes every systematic adaptation.
"""
from __future__ import annotations

import hashlib
import json
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parents[4]
OUT = Path(__file__).resolve().parent
NUMERIC_PIN = "2c5ca191a5326ece13f334c262bce79f8d816863"
SEMANTIC_PIN = "994b07012884966ca2fafb731deb3ad5de0731f9"
PARENT = "OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1"
PARENT_IMPORT = "OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1"
NAMESPACE = PARENT + "_H2_R2"
TARGET_PATH = "reductions/Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H3.R1.H1.R1.H2.R2.lean"
PREFIX = "verification/e107-reduced-9538/session-b95b/numeric/"
SPLIT = PREFIX + "canonical-chunks-proposal/separate/"
NUMERIC_MODULES = ["ChunkCore"] + [f"Block{i}" for i in range(49)] + [
    "Symbolic", "Bridge", "BoundCore", "CopyCore", "E107MaskCutA639"]
PATHS = {m: SPLIT + m + ".lean" for m in NUMERIC_MODULES[:-3]}
PATHS.update({"BoundCore": PREFIX + "bound-case10/BoundCore.lean",
              "CopyCore": PREFIX + "copy-batch/CopyCore.lean",
              "E107MaskCutA639": "lemmas/E107MaskCutA639.lean"})
SEMANTIC_MODULES = ["SemanticRowsBridge", "SemanticAtoms", "SemanticRows",
                    "SemanticUnits", "SemanticAssembly"]


def sha(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def read_source(pin: str, path: str):
    data = subprocess.check_output(["git", "show", f"{pin}:{path}"], cwd=ROOT)
    blob = hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()
    observed = subprocess.check_output(["git", "rev-parse", f"{pin}:{path}"],
                                      cwd=ROOT, text=True).strip()
    assert observed == blob
    return data.decode(), {"source_commit": pin, "repository_path": path,
                           "git_blob": blob, "sha256": sha(data), "bytes": len(data)}


DECL = re.compile(r"^(?P<private>private )?(?P<noncomputable>noncomputable )?(?P<kind>def|abbrev|structure|inductive|class|instance|theorem|lemma) (?P<name>[^\s:({]+)", re.M)
DATA_KINDS = {"def", "abbrev", "structure", "inductive", "class", "instance"}


def transform(module: str, source: str):
    changes = []
    if module == "CopyCore":
        start = source.index("private def validWords : Array Nat :=")
        stop = source.index("theorem certified", start)
        source = ("namespace E107Copy91\nopen OMA.E107CompactProof Fleet107\n\n"
                  + source[start:stop] + "\nend E107Copy91\n")
        changes.append({"operation": "retain exact semantic span only",
                        "start_marker": "private def validWords : Array Nat :=",
                        "end_before_marker": "theorem certified",
                        "reason": "The string decoder and its certificate theorem are unused by the semantic Refuted predicate and the mask trace interface."})

    lines = source.splitlines(keepends=True)
    retained = []
    active_options = []
    for line in lines:
        if re.match(r"^import\s", line):
            changes.append({"operation": "omit custom source import", "text": line.strip()})
            continue
        if re.match(r"^#print axioms\b", line):
            changes.append({"operation": "move diagnostic outside candidate", "text": line.strip()})
            continue
        option = re.fullmatch(r"set_option (maxRecDepth|maxHeartbeats) (\d+)\s*\n?", line)
        if option:
            entry = (option.group(1), option.group(2))
            if entry not in active_options:
                active_options.append(entry)
            changes.append({"operation": "scope numerical option to subsequent declarations",
                            "text": line.strip()})
            continue
        if DECL.match(line) and active_options:
            retained.extend(f"set_option {name} {value} in\n" for name, value in active_options)
        retained.append(line)
    source = "".join(retained)

    matches = list(DECL.finditer(source))
    patches = []
    for j, match in enumerate(matches):
        end = matches[j + 1].start() if j + 1 < len(matches) else len(source)
        fragment = source[match.end():end]
        header = fragment.split(":=", 1)[0].split("\n  |", 1)[0].split("\nwhere", 1)[0]
        binder = ""
        if match.group("kind") not in {"structure", "inductive", "class"}:
            for var in ["α", "β"]:
                if var in header and not re.search(r"[({]\s*" + var + r"\s*:", header):
                    typ = "Type" if module in {"BoundCore", "SemanticAtoms"} else ("Type u" if var == "α" else "Type v")
                    binder += f" {{{var} : {typ}}}"
        private = match.group("kind") in DATA_KINDS and not match.group("private")
        head = ("private " if private else "") + match.group(0) + binder
        if private or binder:
            changes.append({"operation": "explicit support visibility/type parameters",
                            "declaration": match.group("name"), "private_added": private,
                            "explicit_binders": binder.strip()})
        patches.append((match.start(), match.end(), head))
    for start, end, replacement in reversed(patches):
        source = source[:start] + replacement + source[end:]
    return source.rstrip() + "\n", changes


ATTRIBUTION = """/-!
Conditional semantic range reduction, sess-20261211-2010-3823.

The registered parent authors and the sixteen-label geometric obstruction
authors (2d45c8d2546aa171), W9061580/W9061629, b95b, 92ea, a639, and the original
selection, classification, solver, resolution and certificate authors retain
their credit. This package composes the proved semantic bridge with four real
finite refutation hypotheses. It does not assert that those hypotheses have
already been proved or hide them behind an algorithm-success assertion.

Original source annotations below describe their original modules. The source
manifest records the present adaptations: imports and diagnostics are removed,
support data is private, generic type parameters are made explicit, and numeric
options are scoped to declarations. Every mathematical adaptation is checked
again in this module. The original Boolean-dispatch reducer is not resubmitted.
-/

universe u v

"""


RANGE_BODY = """/-- These are the original semantic refutation predicates, partitioned by index. -/
def H1 : Prop := ∀ i : Nat, i < 256 → E107Copy91.Refuted i

def H2 : Prop := ∀ i : Nat, 256 ≤ i → i < 512 → E107Copy91.Refuted i

def H3 : Prop := ∀ i : Nat, 512 ≤ i → i < 768 → E107Copy91.Refuted i

def H4 : Prop := ∀ i : Nat, 768 ≤ i → i < 990 → E107Copy91.Refuted i

theorem all_refuted_of_ranges (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4) :
    ∀ i : Fin 990, E107Copy91.Refuted i.val := by
  intro i
  by_cases first : i.val < 256
  · exact h1 i.val first
  by_cases second : i.val < 512
  · exact h2 i.val (by omega) second
  by_cases third : i.val < 768
  · exact h3 i.val (by omega) third
  exact h4 i.val (by omega) i.isLt
"""


PUBLIC_TRACE = """/-- Start a certificate with the exact original 9538 clauses and 14 unit clauses.
Only natural-number data is needed by a child importing this reducer. -/
theorem trace_start (i : Nat) (chunks : Nat → Nat × Nat) :
    E107MaskCutA639.Certified i chunks 9552 :=
  E107MaskCutA639.start i chunks

/-- Append a batch whose decidable parent checks have actually been proved. -/
theorem trace_extend (i k : Nat) (chunks : Nat → Nat × Nat) (zs : List Nat)
    (h : E107MaskCutA639.Certified i chunks k)
    (checked : E107MaskCutA639.checks i chunks k zs = true) :
    E107MaskCutA639.Certified i chunks (k + zs.length) :=
  E107MaskCutA639.extend h checked

/-- A certified final empty clause proves the actual semantic case predicate. -/
theorem trace_finalize (i k : Nat) (chunks : Nat → Nat × Nat)
    (h : E107MaskCutA639.Certified i chunks (k + 1))
    (zero : E107MaskCutA639.atId i chunks k = Fleet107.empty) :
    E107Copy91.Refuted i :=
  E107MaskCutA639.finalize h zero

"""


def main():
    source_records = []
    pieces = []
    for module in NUMERIC_MODULES + SEMANTIC_MODULES:
        pin = NUMERIC_PIN if module in NUMERIC_MODULES else SEMANTIC_PIN
        path = PATHS[module] if module in PATHS else f"lemmas/E107SemanticAssembly3823/{module}.lean"
        source, info = read_source(pin, path)
        transformed, changes = transform(module, source)
        info.update(module=module, transformed_sha256=sha(transformed.encode()),
                    transformed_bytes=len(transformed.encode()), transformations=changes)
        source_records.append(info)
        pieces.append(f"/- Source component: {module}. -/\n" + transformed)
    tail = (f"namespace {NAMESPACE}\n\n" + PUBLIC_TRACE + RANGE_BODY +
            f"\ntheorem main : H1 → H2 → H3 → H4 →\n    {PARENT}.H2 := by\n"
            "  intro h1 h2 h3 h4\n"
            "  exact E107SemanticAssembly3823.registered_H2_of_all_refuted\n"
            "    (all_refuted_of_ranges h1 h2 h3 h4)\n\n"
            f"end {NAMESPACE}\n")
    body = ATTRIBUTION + "\n".join(pieces) + "\n" + tail
    candidate = f"import {PARENT_IMPORT}\n\n" + body
    assert len(candidate.encode()) < 512 * 1024
    candidate_path = OUT / "candidate" / TARGET_PATH
    candidate_path.parent.mkdir(parents=True, exist_ok=True)
    candidate_path.write_text(candidate)

    lemma_root = ROOT / "lemmas/E107SemanticAssembly3823"
    ranges = ("import lemmas.E107SemanticAssembly3823.SemanticAssembly\n"
              "import E107MaskCutA639\n\n" + ATTRIBUTION +
              "namespace E107SemanticAssembly3823.ReductionR2Ranges\n\n" +
              PUBLIC_TRACE + RANGE_BODY +
              f"\ntheorem registered_H2_of_ranges (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4) :\n    {PARENT}.H2 :=\n"
              "  E107SemanticAssembly3823.registered_H2_of_all_refuted\n"
              "    (all_refuted_of_ranges h1 h2 h3 h4)\n\n"
              "#print axioms trace_start\n#print axioms trace_extend\n#print axioms trace_finalize\n"
              "#print axioms all_refuted_of_ranges\n#print axioms registered_H2_of_ranges\n"
              "end E107SemanticAssembly3823.ReductionR2Ranges\n")
    (lemma_root / "ReductionR2Ranges.lean").write_text(ranges)
    diagnostic = ("import lemmas.E107SemanticAssembly3823.SemanticRegisteredH2\n\n" + body +
                  "\n" + "".join(f"#print axioms {NAMESPACE}.{name}\n" for name in
                    ["trace_start", "trace_extend", "trace_finalize", "all_refuted_of_ranges", "main"]))
    (lemma_root / "ReductionR2Diagnostic.lean").write_text(diagnostic)

    smoke = (f"import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R2\n\n"
             f"namespace E107ChildSmoke3823\nopen {NAMESPACE}\n\n"
             "theorem empty_batch_preserves_start (i : Nat) (chunks : Nat → Nat × Nat) :\n"
             "    trace_start i chunks =\n"
             "      trace_extend i 9552 chunks [] (trace_start i chunks) (by rfl) := by\n"
             "  rfl\n\n"
             "/- The partially applied finalizer must also elaborate using only Nat data. -/\n"
             "theorem child_interface (i : Nat) (chunks : Nat → Nat × Nat) : True := by\n"
             "  have started := trace_start i chunks\n"
             "  have extended := trace_extend i 9552 chunks [] started (by rfl)\n"
             "  have finish := trace_finalize i 9551 chunks extended\n"
             "  have same : finish = finish := rfl\n"
             "  exact same.rec True.intro\n\n"
             "#print axioms empty_batch_preserves_start\n#print axioms child_interface\n"
             "end E107ChildSmoke3823\n")
    checks = OUT / "checks"
    checks.mkdir(exist_ok=True)
    (checks / "ChildImportSmoke.lean").write_text(smoke)
    diagnostic_smoke = smoke.replace(
        "import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R2\n",
        "import lemmas.E107SemanticAssembly3823.ReductionR2Diagnostic\n", 1)
    (lemma_root / "ReductionR2ChildSmoke.lean").write_text(diagnostic_smoke)

    manifest = {
        "status": "PREPARED_NOT_COMPILED", "session": "sess-20261211-2010-3823",
        "claim_commit": SEMANTIC_PIN, "numeric_source_commit": NUMERIC_PIN,
        "canonical_base": "3d96681afa87100030a8c6adcfb96fe47748ba1f",
        "parent_blob": "d059dd3b395b1106ce8620566f0614a5247c4f27",
        "target_path": TARGET_PATH, "target": PARENT + ".H2",
        "candidate_path": str(candidate_path.relative_to(ROOT)),
        "candidate_sha256": sha(candidate.encode()), "candidate_bytes": len(candidate.encode()),
        "range_partition": [[0, 256], [256, 512], [512, 768], [768, 990]],
        "range_semantics": "For each index in the stated half-open interval, actual E107Copy91.Refuted i; all cases remain explicit hypotheses.",
        "public_child_api": [NAMESPACE + "." + n for n in ["trace_start", "trace_extend", "trace_finalize"]],
        "official_checker_run": False, "registered_problem_solved": False,
        "source_components": source_records,
        "omissions": ["CopyCore string decoder and unused certified theorem", "custom source imports", "named axiom diagnostics from the canonical candidate"],
        "checks_pending": ["unchanged static linter", "strict diagnostic compile", "independent kernel replay", "child import smoke", "canonical stock checker"],
    }
    (OUT / "preparation-manifest.json").write_text(json.dumps(manifest, indent=2) + "\n")
    print(json.dumps({k: manifest[k] for k in ["status", "candidate_path", "candidate_sha256", "candidate_bytes"]}))


if __name__ == "__main__":
    main()
