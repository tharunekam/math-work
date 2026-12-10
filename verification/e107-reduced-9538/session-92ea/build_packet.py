#!/usr/bin/env python3
"""Build the E107 four-range packet; copy data/proof bodies without alteration.

Only support visibility and explicit type binders change.  The builder reads Git
objects into its own lint fixture and never changes a repository worktree.  It
does not compile Lean or invoke the stock checker.
"""
from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess

AREA = Path(__file__).resolve().parent
SOURCE_SHA = "26ecbd332c473bb4bc3ac52147a44ca009ea9d33ae599e022a9a804675afb3cb"
SOURCE_BYTES = 413309
SOURCE_BLOB = "e846137a754b69cb4dfec5e82ffae9845a6d5c78"
SOURCE_COMMIT = "5f7caee863704c244145fe84a90e180e76212c8d"
SOURCE_PATH = "verification/e107-reduced-9538/one-split/sess-20261209-0333-bdd2/registered/proofs/Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H3.R1.H1.R1.H2.lean"
DEFAULT_BASE = "c6e778012e2186c25834ce22e746123c19c5e7f2"
PARENT_ID = "Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H3.R1.H1.R1"
TARGET_ID = PARENT_ID + ".H2"
REDUCTION_ID = TARGET_ID + ".R1"
TARGET = "OMA.R_" + PARENT_ID.replace(".", "_") + ".H2"
NAMESPACE = "OMA.R_" + REDUCTION_ID.replace(".", "_")
MODULE = "OMAReductions.R_" + REDUCTION_ID.replace(".", "_")
PARENT_MODULE = "OMAReductions.R_" + PARENT_ID.replace(".", "_")
RANGES = ((0, 256), (256, 512), (512, 768), (768, 990))
PUBLIC_SUPPORT = re.compile(
    r"^(?P<indent>[ \t]*)(?P<mods>(?:(?:noncomputable|protected|nonrec|scoped|local)[ \t]+)*)"
    r"(?P<kind>def|abbrev|structure|inductive|class|instance)\b(?P<rest>[^\n]*)", re.M)
WINDOW_BLOCK = re.compile(
    r"(?P<options>(?:^set_option [^\n]+\n)*)"
    r"^private theorem e107Window_(?P<lo>\d+)_(?P<hi>\d+) : "
    r"E107Window e107DispatchCase (?P<start>\d+) (?P<count>\d+) :="
    r"(?P<proof>.*?)(?=\n\n|\Z)", re.M | re.S)
BINDER_CHANGES = (
    ("private def Segment.leaf (", "private def Segment.leaf {α : Type} ("),
    ("private def Segment.join (", "private def Segment.join {α : Type} ("),
    ("theorem arrayReadOfListEq (", "theorem arrayReadOfListEq {α : Type u} ("),
    ("private def chooseFrom (", "private def chooseFrom {α : Type u} ("),
    ("private theorem chooseFrom_mem (", "private theorem chooseFrom_mem {α : Type u} ("),
    ("private def select (", "private def select {α : Type u} ("),
    ("theorem all_selected {P", "theorem all_selected {α : Type u} {P"),
    ("theorem all_selected_append {P", "theorem all_selected_append {α : Type u} {P"),
)


def describe(raw: bytes) -> dict:
    blob = hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()
    return {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(), "git_blob": blob}


def git_source(repository: Path, commit: str, path: str) -> bytes:
    return subprocess.check_output(["git", "-C", str(repository), "show", f"{commit}:{path}"])


def write(root: Path, path: str, raw: bytes) -> None:
    destination = root / path
    destination.parent.mkdir(parents=True, exist_ok=True)
    destination.write_bytes(raw)


def support(prefix: str) -> tuple[str, list[dict]]:
    additions = []

    def private(match: re.Match) -> str:
        additions.append({"original_line": prefix.count("\n", 0, match.start()) + 1,
                          "kind": match["kind"], "header": match[0].strip()})
        return match["indent"] + "private " + match["mods"] + match["kind"] + match["rest"]

    scoped = PUBLIC_SUPPORT.sub(private, prefix)
    assert len(additions) == 50 and not PUBLIC_SUPPORT.search(scoped)
    for old, new in BINDER_CHANGES:
        assert scoped.count(old) == 1, old
        scoped = scoped.replace(old, new, 1)
    import_line = f"import {PARENT_MODULE}\n"
    scoped = scoped.replace(import_line, import_line + "\nuniverse u\n", 1)
    recovered = scoped.replace("\nuniverse u\n", "", 1)
    for old, new in reversed(BINDER_CHANGES):
        recovered = recovered.replace(new, old, 1)
    lines = recovered.splitlines(keepends=True)
    for addition in additions:
        index = addition["original_line"] - 1
        lines[index] = lines[index].replace("private ", "", 1)
    assert "".join(lines) == prefix
    return scoped, additions


def reduction_tail() -> str:
    hypotheses = "\n\n".join(
        f"/-- Frozen obstruction checks in the half-open interval [{lo}, {hi}). -/\n"
        f"def H{k} : Prop := E107Window e107DispatchCase {lo} {hi - lo}"
        for k, (lo, hi) in enumerate(RANGES, 1))
    return f"""end OMA.E107CompactProof

namespace {NAMESPACE}

open OMA.E107CompactProof

{hypotheses}

theorem main : H1 → H2 → H3 → H4 → {TARGET} := by
  intro h1 h2 h3 h4
  have left : E107Window e107DispatchCase 0 512 :=
    e107WindowJoin (s := 0) (n := 256) (m := 256) h1 h2
  have right : E107Window e107DispatchCase 512 478 :=
    e107WindowJoin (s := 512) (n := 256) (m := 222) h3 h4
  have allCases : E107Window e107DispatchCase 0 990 :=
    e107WindowJoin (s := 0) (n := 512) (m := 478) left right
  apply target_from_checks
  intro i
  have h := allCases i
  change complete ⟨(0+i.val)%990, _⟩ at h
  simpa only [Nat.zero_add, Nat.mod_eq_of_lt i.isLt] using h

end {NAMESPACE}
"""


def proof_source(k: int, lo: int, hi: int, blocks: list[dict]) -> str:
    selected = [b for b in blocks if lo <= b["lo"] and b["hi"] <= hi]
    assert any((b["lo"], b["hi"]) == (lo, hi) for b in selected)
    body = "\n\n".join(b["source"] for b in selected)
    return f"""import {MODULE}

/-!
Original source: math-work commit {SOURCE_COMMIT}.
This file checks only [{lo}, {hi}); its original per-32 kernel decisions and
local joins are copied verbatim from the frozen proof.
-/

open private OMA.E107CompactProof.E107Window OMA.E107CompactProof.e107DispatchCase OMA.E107CompactProof.e107WindowJoin from {MODULE}

namespace OMA.E107CompactProof

{body}

end OMA.E107CompactProof

theorem OMA.solution : {NAMESPACE}.H{k} :=
  OMA.E107CompactProof.e107Window_{lo}_{hi}
"""


def validate(packet: Path, upstream: Path, base: str, files: dict) -> dict:
    fixture = AREA / "static-validation"
    fixture.mkdir(exist_ok=True)
    trusted = {}
    paths = ["tools/lint.py", "tools/check.sh", "tools/oma_guard.lean",
             "tools/oma_stage.lean", "tools/proof_checkout.py", "data/catalog.json"]
    current = TARGET_ID
    while match := re.fullmatch(r"(.+)\.R(\d{1,2})\.H([1-4])", current):
        parent = f"{match[1]}.R{match[2]}"
        paths.append(f"reductions/{parent}.lean")
        current = match[1]
    for path in paths:
        raw = git_source(upstream, base, path)
        write(fixture, path, raw)
        trusted[path] = describe(raw)
    for path in files:
        write(fixture, path, (packet / path).read_bytes())
    results = []
    for path in files:
        command = ["python3", "-I", "tools/lint.py", path, "data/catalog.json"]
        run = subprocess.run(command, cwd=fixture, capture_output=True, text=True)
        record = {"command": command, "exit_code": run.returncode,
                  "stdout": run.stdout, "stderr": run.stderr}
        verdict = json.loads(run.stdout)
        assert run.returncode == 0 and verdict["ok"] is True, record
        if path.startswith("reductions/"):
            assert verdict["target"] == TARGET, verdict
            assert verdict["imports"] == PARENT_MODULE, verdict
            assert verdict["theorem"] == NAMESPACE + ".main", verdict
            assert len(verdict["hypotheses"]) == 4, verdict
        else:
            k = int(re.search(r"\.H([1-4])\.lean$", path)[1])
            assert verdict["target"] == f"{NAMESPACE}.H{k}", verdict
            assert verdict["imports"] == MODULE, verdict
            assert verdict["theorem"] == "OMA.solution", verdict
        results.append(record)
    report = {"base": base, "trusted_sources": trusted, "checks": results}
    write(fixture, "report.json", (json.dumps(report, indent=2) + "\n").encode())
    return report


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--upstream", type=Path, default=AREA.parent / "upstream")
    parser.add_argument("--base", default=DEFAULT_BASE)
    parser.add_argument("--skip-lint", action="store_true")
    args = parser.parse_args()
    assert re.fullmatch(r"[0-9a-f]{40}", args.base)
    source = (AREA / "Original.lean").read_bytes()
    assert describe(source) == {"bytes": SOURCE_BYTES, "sha256": SOURCE_SHA, "git_blob": SOURCE_BLOB}
    original = source.decode("utf-8")
    assert original.startswith(f"import {PARENT_MODULE}\n")
    matches = list(WINDOW_BLOCK.finditer(original))
    assert matches
    prefix = original[:matches[0].start()]
    assert len(prefix.encode()) == 403150
    scoped, additions = support(prefix)
    blocks = []
    for match in matches:
        lo, hi, start, count = (int(match[key]) for key in ("lo", "hi", "start", "count"))
        assert lo == start and hi - lo == count
        blocks.append({"lo": lo, "hi": hi, "source": match[0],
                       "kernel_decide": "by decide +kernel" in match["proof"]})
    leaves = [b for b in blocks if b["kernel_decide"]]
    assert [(b["lo"], b["hi"]) for b in leaves] == [
        (lo, min(lo + 32, 990)) for lo in range(0, 990, 32)]
    assert len(blocks) == 61 and len(leaves) == 31
    omitted = [b for b in blocks if not any(lo <= b["lo"] and b["hi"] <= hi for lo, hi in RANGES)]
    assert [(b["lo"], b["hi"]) for b in omitted] == [(0, 512), (512, 990), (0, 990)]
    packet = AREA / "packet"
    packet.mkdir(exist_ok=True)
    reduction = (scoped + reduction_tail()).encode()
    files = {f"reductions/{REDUCTION_ID}.lean": reduction}
    for k, (lo, hi) in enumerate(RANGES, 1):
        files[f"proofs/{REDUCTION_ID}.H{k}.lean"] = proof_source(k, lo, hi, blocks).encode()
    for path, raw in files.items():
        assert len(raw) < 512 * 1024
        write(packet, path, raw)
    numeric = r"\b(?:0x[0-9a-fA-F]+|[0-9]+)\b"
    assert re.findall(numeric, prefix) == re.findall(numeric, scoped)
    assert len(PUBLIC_SUPPORT.findall(reduction.decode())) == 4
    assert all(raw.count(b"theorem OMA.solution :") == 1 for path, raw in files.items()
               if path.startswith("proofs/"))
    lint = None if args.skip_lint else validate(packet, args.upstream.resolve(), args.base, files)
    manifest = {
        "format": "e107-four-range-packet-v1",
        "source": {"repository": "tharunekam/math-work", "commit": SOURCE_COMMIT,
                   "path": SOURCE_PATH, "local_name": "Original.lean", **describe(source)},
        "canonical_base": args.base, "target_id": TARGET_ID, "target": TARGET,
        "reduction_id": REDUCTION_ID, "reduction_namespace": NAMESPACE,
        "original_support": describe(prefix.encode()), "scoped_support": describe(scoped.encode()),
        "support_changes": {"added_private": additions, "explicit_type_binders": list(BINDER_CHANGES),
                            "added_universe": "u", "reverse_patch_exact": True,
                            "all_numeric_tokens_identical": True},
        "intervals": [{"hypothesis": f"H{k}", "start": lo, "end_exclusive": hi,
                       "count": hi-lo, "kernel_blocks": sum(
                           b["kernel_decide"] and lo <= b["lo"] and b["hi"] <= hi for b in blocks)}
                      for k, (lo, hi) in enumerate(RANGES, 1)],
        "original_proof_blocks": [{"start": b["lo"], "end_exclusive": b["hi"],
                                   "kernel_decide": b["kernel_decide"], **describe(b["source"].encode())}
                                  for b in blocks],
        "files": {path: describe(raw) for path, raw in files.items()},
        "validation": {"static_lint": "passed" if lint else "not_run",
                       "static_report": describe((AREA / "static-validation/report.json").read_bytes()) if lint else None,
                       "native_compilation": "pending", "independent_leanchecker": "pending",
                       "stock_checker": "pending"},
        "builder": describe(Path(__file__).read_bytes()),
    }
    write(packet, "manifest.json", (json.dumps(manifest, indent=2) + "\n").encode())
    print(json.dumps({"packet": str(packet), "files": manifest["files"],
                      "intervals": manifest["intervals"], "validation": manifest["validation"]}, indent=2))


if __name__ == "__main__":
    main()
