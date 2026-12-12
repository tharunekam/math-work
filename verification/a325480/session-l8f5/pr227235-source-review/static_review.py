#!/usr/bin/env python3
"""Reproduce a source-only inventory. This program does not invoke Lean."""

from pathlib import Path
import hashlib
import json
import re

ROOT = Path(__file__).resolve().parent
SOURCE = ROOT / "oeis-a325480.R1.H3.R2.H3.R1.H2.lean"
EXPECTED_SHA256 = "f1e5ebcb7e90913d520ebd775c5cfadc2a20799092d3515a4d828a02b92a4e65"
EXPECTED_BLOB = "e350c037ce7625606a1e9390ccf4ebed77fc4fdd"


def code_only(text):
    """Mask comments and strings; preserve positions for this lexical inventory."""
    out, i, depth, quoted = [], 0, 0, False
    while i < len(text):
        if depth:
            if text.startswith("/-", i):
                depth += 1
                out.extend("  ")
                i += 2
            elif text.startswith("-/", i):
                depth -= 1
                out.extend("  ")
                i += 2
            else:
                out.append("\n" if text[i] == "\n" else " ")
                i += 1
        elif quoted:
            if text[i] == "\\":
                out.extend("  ")
                i += 2
            elif text[i] == '"':
                quoted = False
                out.append(" ")
                i += 1
            else:
                out.append("\n" if text[i] == "\n" else " ")
                i += 1
        elif text.startswith("/-", i):
            depth = 1
            out.extend("  ")
            i += 2
        elif text.startswith("--", i):
            j = text.find("\n", i)
            j = len(text) if j < 0 else j
            out.extend(" " * (j - i))
            i = j
        elif text[i] == '"':
            quoted = True
            out.append(" ")
            i += 1
        else:
            out.append(text[i])
            i += 1
    assert depth == 0 and not quoted, "Unterminated comment or string"
    return "".join(out)


def blob(b):
    return hashlib.sha1(b"blob " + str(len(b)).encode() + b"\0" + b).hexdigest()


raw = SOURCE.read_bytes()
assert hashlib.sha256(raw).hexdigest() == EXPECTED_SHA256
assert blob(raw) == EXPECTED_BLOB
text = raw.decode("utf-8")
code = code_only(text)
lines = code.splitlines()
tokens = [
    "sorry", "sorryAx", "admit", "axiom", "unsafe", "native_decide",
    "implemented_by", "extern", "ofReduceBool", "ofReduceNat", "skipKernelTC",
    "addDeclWithoutChecking", "trustCompiler", "withoutModifyingEnv", "evalExpr",
    "unsafeCast", "axiomDecl", "elab", "macro", "syntax", "run_tac", "run_elab",
    "initialize", "builtin_initialize", "variable", "parameter", "include", "omit",
]
hits = {token: len(re.findall(r"\b" + re.escape(token) + r"\b", code)) for token in tokens}
assert not any(hits.values()), hits
imports = re.findall(r"^import\s+(\S+)\s*$", code, re.M)
assert imports == ["OMAReductions.R_oeis_a325480_R1_H3_R2_H3_R1"]
options = [{"line": i, "text": line.strip()} for i, line in enumerate(lines, 1)
           if re.match(r"^\s*set_option\b", line)]
assert len(options) == 10
assert all(x["text"] == "set_option maxHeartbeats 0 in" for x in options)
kernel_decisions = len(re.findall(r"\bdecide\s+\+kernel\b", code))
assert kernel_decisions == 501
metrics = []
for seed in range(25, 35):
    pattern = (r"^abbrev top" + str(seed) + r"\b[\s\S]*?"
               r"(?=^theorem seed" + str(seed) + r"\b)")
    match = re.search(pattern, code, re.M)
    assert match
    seed_signature = re.search(
        r"^theorem seed" + str(seed) + r"\s*:\s*checkOwnerSeed 36 "
        + str(seed) + r" = true :=\s*\n\s*Free\.cover_seed r36 \(by decide\) top"
        + str(seed) + r"\b", code, re.M)
    assert seed_signature
    metrics.append({
        "seed": seed,
        "top_line": code.count("\n", 0, match.start()) + 1,
        "seed_theorem_line": code.count("\n", 0, seed_signature.start()) + 1,
        "kernel_decisions": len(re.findall(r"\bdecide\s+\+kernel\b", match.group())),
        "local_have_count": len(re.findall(r"\bhave\b", match.group())),
        "block_characters": len(match.group()),
        "written_conclusion": f"A325480Modular.checkOwnerSeed 36 {seed} = true",
    })
assert sum(x["kernel_decisions"] for x in metrics) == kernel_decisions
target = "OMA.R_oeis_a325480_R1_H3_R2_H3_R1.H2"
assert re.search(r"^theorem OMA\.solution\s*:\s*" + re.escape(target) + r"\s*:= by", code, re.M)
target_text = (ROOT / "current-target-reduction.lean").read_text()
definition = "def H2 : Prop := ∀ i < 35, 25 ≤ i → A325480Modular.checkOwnerSeed 36 i = true"
assert definition in target_text
pins = json.loads((ROOT / "current-dependency-pins.json").read_text())
for row in pins["rows"]:
    data = (ROOT / row["local_file"]).read_bytes()
    assert len(data) == row["bytes"]
    assert hashlib.sha256(data).hexdigest() == row["sha256"]
    assert blob(data) == row["git_blob"]
declarations = []
for i, line in enumerate(lines, 1):
    match = re.match(r"^(?:(private|protected) )?(def|abbrev|theorem|lemma)\s+(\S+)", line)
    if match:
        declarations.append({"line": i, "visibility_prefix": match.group(1),
                             "kind": match.group(2), "name_as_written": match.group(3)})
result = {
    "schema": "a325-pr227235-read-only-source-review-v1",
    "session_id": "sess-20261211-2248-l8f5",
    "status": "SOURCE_REVIEW_NO_BLOCKER_TO_UNCHANGED_REPLAY",
    "author_credit": "Existing adammcarter PR227235; authorship and PR ownership stay with adammcarter.",
    "source": json.loads((ROOT / "source-pins.json").read_text()),
    "source_characters": len(text),
    "source_lines": len(text.splitlines()),
    "native_compiler_run": False,
    "independent_kernel_run": False,
    "recursive_axiom_report_executed": False,
    "native_replay_verdict": None,
    "H2_proved_by_this_review": False,
    "root_problem_proved_by_this_review": False,
    "imports": imports,
    "written_solution_type": target,
    "current_H2_definition": definition,
    "additional_final_theorem_hypotheses_in_source": [],
    "prohibited_token_counts_after_comment_string_mask": hits,
    "hash_commands_after_comment_string_mask": re.findall(r"^\s*#[A-Za-z_]+", code, re.M),
    "attribute_commands_after_comment_string_mask": re.findall(r"^\s*attribute\b.*", code, re.M),
    "resource_options": options,
    "kernel_decision_count": kernel_decisions,
    "less_than_adjacent_to_letter_occurrences": len(re.findall(r"<[A-Za-z]", code)),
    "seed_blocks": metrics,
    "canonical_dependencies": pins,
    "main_proof_chain": [
        {"namespace": "A325480Modular.Cert", "source_lines": [12, 241],
         "role": "Original cofactor rejection kills canonical masks; exhaustive child coverage implies canonical sift completion."},
        {"namespace": "A325480Modular.Fast", "source_lines": [243, 780],
         "role": "Guarded natural-number optimizations are proved equivalent to the original certificate predicates."},
        {"namespace": "A325480Modular.Free", "source_lines": [782, 1299],
         "role": "Cover quantifies over every valid completion and permits any remaining prime via proved permutations; cover_seed yields checkOwnerSeed."},
        {"namespace": "A325480Modular.Cheap", "source_lines": [1301, 1739],
         "role": "Residue-class child masks and complementary interval trees jointly cover every valid offset, with soundness proved for both parts."},
        {"namespace": "A325480Modular", "source_lines": [1741, 2476],
         "role": "501 kernel decisions compose ten finite Cover proofs and ten exact seed conclusions."},
        {"namespace": "OMA", "source_lines": [2480, 2492],
         "role": "interval_cases dispatches exactly seeds 25 through 34 to prove the existing H2 definition."},
    ],
    "replay_conditions": [
        "Use the original source bytes and exact current target/import closure.",
        "Do not import this proof together with the separate Owner36LookupBlocks/helper chain, which has overlapping namespace declarations.",
        "Compile with the genuine current stock toolchain and independently kernel-check the resulting module.",
        "Bind OMA.solution to the canonical H2 type and recursively audit its actual axioms; require only propext, Classical.choice and Quot.sound.",
        "Record actual command, runtime/source hashes, raw outputs, exits and memory/time; author-reported performance is not a measurement by this review.",
    ],
    "limits": [
        "A lexical inventory and mathematical source review do not establish elaboration or kernel acceptance.",
        "Absence of new axiom declarations does not by itself establish the recursive axiom closure of imported declarations.",
        "The current dependency comparison is fixed at main commit 5d286366940bf15525d62d1506393ea5b9f06e7b, not a promise about future main.",
        "The supplied PR proves only the registered H2 seed range, not all A325480 obligations.",
    ],
}
assert not result["hash_commands_after_comment_string_mask"]
assert not result["attribute_commands_after_comment_string_mask"]
(ROOT / "source-audit.json").write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
(ROOT / "declarations.json").write_text(json.dumps(declarations, indent=2) + "\n")
print(json.dumps({"status": result["status"], "declarations": len(declarations),
                  "kernel_decisions": kernel_decisions, "native_replay_verdict": None}))
