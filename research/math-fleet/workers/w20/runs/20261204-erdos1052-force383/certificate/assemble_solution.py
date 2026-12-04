"""Assemble an UNVERIFIED exact-target Lean candidate from local components.

This script never edits a checker, runs Lean, declares acceptance, or inserts
proof placeholders. Every numerical root claim remains a kernel obligation.
"""

from __future__ import annotations

import argparse
from datetime import datetime, timezone
import hashlib
import json
from pathlib import Path
import re


HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
TARGET_ID = "Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R2.H2.R1.H2.R1.H2.R1.H2.R1.H2.R2.H2"
IMPORT_MODULE = "OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2"
TARGET_TYPE = "OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2.H2"
CHECKER_COMMIT = "f9ea568c5c40573e7a550f4486500563deba3bc2"
FORMAL_COMMIT = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
PREREQUISITE_BLOB = "05d77cacddf7900a8e02bbb00710f121fd364e36"
LIMIT = 512 * 1024

COMPONENTS = [
    "finite-exclusions/FiniteExclusions.lean",
    "finite-exclusions/GapAfter383.lean",
    "finite-exclusions/RefinedForest.lean",
    "finite-exclusions/ReservedTerminalBudget.lean",
    "finite-exclusions/TerminalTokenCount.lean",
    "finite-exclusions/PureTerminalTail.lean",
    "finite-exclusions/ResidualStep.lean",
    "finite-exclusions/DivisorKnapsack.lean",
    "finite-exclusions/OddTerminalCost.lean",
    "finite-exclusions/FixedPointKnapsack.lean",
    "finite-exclusions/PrimeTokenCount.lean",
    "finite-exclusions/DivisorEnumeration.lean",
    "finite-exclusions/SuccessorCertificates.lean",
    "finite-exclusions/CoarseCutoff.lean",
    "finite-exclusions/MinimumTerminal.lean",
    "finite-exclusions/RoundedProduct.lean",
    "certificate/CertificateCore.lean",
    "certificate/CertificateEngine.lean",
    "certificate/CertificateBounds.lean",
    "certificate/StateSemantics.lean",
    "certificate/TerminalSemantics.lean",
    "certificate/StepSemantics.lean",
    "mathematics/LeanCompositeOracle.lean",
    "certificate/ChargeSemantics.lean",
    "certificate/PureCapSemantics.lean",
    "certificate/LeafSemantics.lean",
    "certificate/SubtreeComposition.lean",
    "finite-exclusions/InitialSupport.lean",
    "finite-exclusions/CanonicalInitialSupport.lean",
]


def sha(data):
    return hashlib.sha256(data).hexdigest()


def blank(text):
    return "".join("\n" if c == "\n" else " " for c in text)


def lexical_transform(text, *, mask=False):
    """Handle nested Lean comments and strings without treating their content
    as commands. Keep declaration docs; remove module/research block headers.
    Mask mode preserves positions and hides all comments/string literals.
    """
    out, i, blocks = [], 0, 0
    while i < len(text):
        if text.startswith("--", i):
            end = text.find("\n", i)
            if end == -1:
                end = len(text)
            piece = text[i:end]
            out.append(blank(piece) if mask else piece)
            i = end
        elif text.startswith("/-", i):
            start, depth = i, 1
            i += 2
            while i < len(text) and depth:
                if text.startswith("/-", i):
                    depth += 1
                    i += 2
                elif text.startswith("-/", i):
                    depth -= 1
                    i += 2
                else:
                    i += 1
            if depth:
                raise ValueError("Unclosed Lean block comment")
            piece = text[start:i]
            keep_doc = text.startswith("/--", start)
            if mask or not keep_doc:
                out.append(blank(piece))
                blocks += 1
            else:
                out.append(piece)
        elif text[i] == '"':
            start = i
            i += 1
            while i < len(text):
                if text[i] == "\\":
                    i += 2
                elif text[i] == '"':
                    i += 1
                    break
                else:
                    i += 1
            else:
                raise ValueError("Unclosed Lean string")
            piece = text[start:i]
            out.append(blank(piece) if mask else piece)
        else:
            out.append(text[i])
            i += 1
    return "".join(out), blocks


def sanitize(path):
    raw = path.read_bytes()
    source, removed_blocks = lexical_transform(raw.decode())
    masked, _ = lexical_transform(source, mask=True)
    lines, code_lines = source.splitlines(), masked.splitlines()
    assert len(lines) == len(code_lines)
    kept, removed_imports, removed_commands, removed_options = [], [], [], []
    for lineno, (line, code) in enumerate(zip(lines, code_lines), 1):
        if re.match(r"^\s*import\b", code):
            modules = code.strip().split()[1:]
            if not modules or any(m != IMPORT_MODULE and m != "Mathlib" and not m.startswith("Mathlib.") for m in modules):
                raise ValueError(f"Unexpected import at {path}:{lineno}: {code.strip()}")
            removed_imports.append({"line": lineno, "text": code.strip()})
        elif re.match(r"^\s*#", code):
            removed_commands.append({"line": lineno, "text": code.strip()})
        elif re.match(r"^\s*set_option\b", code) and not re.search(r"\bin\s*$", code):
            removed_options.append({"line": lineno, "text": code.strip()})
        else:
            kept.append(line.rstrip())
    result = re.sub(r"\n{4,}", "\n\n\n", "\n".join(kept)).strip() + "\n"
    metadata = {"file": str(path.relative_to(ROOT)), "raw_bytes": len(raw), "raw_sha256": sha(raw),
                "assembled_bytes": len(result.encode()), "assembled_sha256": sha(result.encode()),
                "removed_block_headers": removed_blocks, "removed_imports": removed_imports,
                "removed_research_commands": removed_commands, "removed_global_options": removed_options}
    return result, metadata


def module_header():
    return f"""import {IMPORT_MODULE}

/-!
# Finite certificate for the force383 reduction

Target: `{TARGET_ID}`.

The proof retains the exact balance and a reserved large prime, bounds the
remaining Euler product by a terminal forest, and checks finite divisor-budget
certificates with upward-rounded integer arithmetic. Pure terminal successors
are bounded by a finite Mersenne list and a geometric tail. Composite screening
only excludes values after a proved compositeness test.

The two numerical root computations below are ordinary kernel proof
obligations. Table generation is separate from transition validation. The
exact target theorem is obtained through `solution_of_root_exclusions`.

Canonical source pin: {CHECKER_COMMIT}.
Verification status is recorded separately in the assembly/checker manifests.
-/

open scoped BigOperators

"""


def whole_roots(fuel):
    lines = ["namespace FleetCertificate.FinalRoots", ""]
    for name, state in [("no383", "no383Initial"), ("with281", "with281Initial")]:
        lines += ["set_option maxRecDepth 100000 in", "set_option maxHeartbeats 0 in",
                  f"theorem {name}_computation :",
                  f"    search W20CompositeOracle.isComposite {fuel} {state} = true := by",
                  "  decide +kernel", "",
                  f"theorem {name}_excluded : ¬ Counterexample {state} :=",
                  f"  absent_of_search W20CompositeOracle.isComposite W20CompositeOracle.isComposite_sound",
                  f"    {state} {fuel} {name}_computation", ""]
    lines += ["end FleetCertificate.FinalRoots", ""]
    return "\n".join(lines), "FleetCertificate.FinalRoots.no383_excluded", "FleetCertificate.FinalRoots.with281_excluded"


def exact_solution(left, right):
    return f"""theorem OMA.solution : {TARGET_TYPE} := by
  apply FleetInitialSupport.solution_of_root_exclusions
  · change ¬ FleetCertificate.Counterexample FleetCertificate.no383Initial
    exact {left}
  · change ¬ FleetCertificate.Counterexample FleetCertificate.with281Initial
    exact {right}
"""


def static_checks(source):
    masked, _ = lexical_transform(source, mask=True)
    forbidden = [r"\b(?:sorry|admit|axiom|native_decide|ofReduceBool|ofReduceNat|trustCompiler|unsafe|partial)\b",
                 r"\b(?:run_cmd|run_elab|run_meta|run_tac|macro|macro_rules|syntax|elab|MetaM|TacticM)\b",
                 r"\bLean\.(?:Meta|Elab)\b", r"(?m)^\s*#"]
    for pattern in forbidden:
        match = re.search(pattern, masked)
        if match:
            raise ValueError(f"Forbidden active source token: {match.group(0)!r}")
    imports = re.findall(r"(?m)^\s*import\s+(.+)$", masked)
    if imports != [IMPORT_MODULE]:
        raise ValueError(f"Wrong final import inventory: {imports}")
    for line in masked.splitlines():
        if re.match(r"^\s*set_option\b", line) and not re.search(r"\bin\s*$", line):
            raise ValueError("Unscoped set_option remains in final candidate")
    expected = "theorem OMA.solution : " + TARGET_TYPE + " := by"
    if source.count(expected) != 1 or len(re.findall(r"\btheorem\s+OMA\.solution\b", masked)) != 1:
        raise ValueError("Exact OMA.solution signature is absent or duplicated")
    if source.count("/-!") != 1:
        raise ValueError("Final candidate must have exactly one module docstring")
    if len(source.encode()) > LIMIT:
        raise ValueError(f"Candidate exceeds512 KiB: {len(source.encode())} bytes")
    return {"one_exact_canonical_import": True, "one_exact_OMA_solution_signature": True,
            "one_module_docstring": True, "no_active_forbidden_tokens": True,
            "only_local_options": True, "within_512_KiB": True,
            "is_canonical_lint": False, "is_Lean_compilation": False}


def assemble(mode, fuel):
    pieces, metadata = [module_header()], []
    for name in COMPONENTS:
        text, record = sanitize(ROOT / name)
        # A source-file boundary also ends local opens/scoped instances.
        # Preserve that isolation when concatenating the components.
        pieces += ["section\n\n", text, "\nend\n\n"]
        metadata.append(record)
    if mode == "whole":
        roots, left, right = whole_roots(fuel)
        pieces += [roots, "\n"]
    else:
        assert mode == "budget512"
        subtree = ROOT / "certificate/subtrees/SubtreesBudget512.lean"
        text, record = sanitize(subtree)
        pieces += ["section\n\n", text, "\nend\n\n"]
        metadata.append(record)
        left = "FleetCertificate.SubtreesBudget512.no383_initial_absent"
        right = "FleetCertificate.SubtreesBudget512.with281_initial_absent"
    pieces += [exact_solution(left, right)]
    source = "".join(pieces)
    checks = static_checks(source)
    manifest = {"schema_version": 1, "status": "UNVERIFIED_ASSEMBLY",
                "assembled_at_utc": datetime.now(timezone.utc).isoformat(),
                "mode": mode, "whole_search_fuel": fuel if mode == "whole" else None,
                "target_id": TARGET_ID, "target_type": TARGET_TYPE, "first_import": IMPORT_MODULE,
                "upstream_path": "proofs/" + TARGET_ID + ".lean",
                "checker_commit": CHECKER_COMMIT, "formal_commit": FORMAL_COMMIT,
                "immediate_prerequisite_git_blob": PREREQUISITE_BLOB,
                "source_bytes": len(source.encode()), "source_sha256": sha(source.encode()),
                "size_limit_bytes": LIMIT, "remaining_size_bytes": LIMIT - len(source.encode()),
                "component_scopes_isolated_by_sections": True,
                "static_screen": checks, "components": metadata,
                "compiler_checked": False, "official_lint_run": False, "official_checked": False,
                "exact_target_acceptance": False, "upstream_submitted": False, "upstream_merged": False,
                "blocking_status": "Component compilation and both numerical root obligations must pass; canonical lint and exact checker have not run on this assembled source."}
    return source, manifest


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--mode", choices=("whole", "budget512"), default="whole")
    parser.add_argument("--fuel", type=int, default=30)
    parser.add_argument("--output-directory", type=Path)
    args = parser.parse_args()
    if not 1 <= args.fuel <= 1000:
        raise ValueError("Fuel must be positive and at most1000")
    source, manifest = assemble(args.mode, args.fuel)
    destination = args.output_directory or ROOT / "assembled" / args.mode
    destination.mkdir(parents=True, exist_ok=True)
    (destination / "proof.lean").write_text(source)
    (destination / "manifest.json").write_text(json.dumps(manifest, indent=2) + "\n")
    print(json.dumps({k: v for k, v in manifest.items() if k != "components"}))


if __name__ == "__main__":
    main()
