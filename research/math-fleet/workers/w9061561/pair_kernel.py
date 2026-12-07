"""Kernel check for canonical A087597 triangular pairs and the unboundedness reduction."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess

UPSTREAM = "437f7c22da6e52a18d7d81e4b544f642e32aafbd"
STATEMENT = "f52fb8fdafb9e832bf15f6914680f987e572d1da"
FORMAL = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
MATHLIB = "0df444a360eaa60ab8c11dca51a86af692955474"
LEAN = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
CONTROL = (153373459223, 11761708997091308611476, 35090685453, 615678102798238250331)
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
NAMESPACE = "W9061561.TriangularPairs"
HERE = Path(__file__).resolve().parent


def git_sha(directory):
    return subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=directory, text=True).strip()


def canonical_definitions(path):
    raw = path.read_bytes()
    git_object = b"blob " + str(len(raw)).encode() + b"\0" + raw
    assert hashlib.sha1(git_object).hexdigest() == STATEMENT
    prefix, marker, tail = raw.partition(b"/-- A087597 is infinite. -/")
    assert marker and tail.strip() == (
        b"theorem main : a087597Set.Infinite := by\n  sorry\n\nend OMA.S_oeis_a087597"
    )
    return prefix + b"end OMA.S_oeis_a087597\n"


def membership_source(rows):
    audited = [NAMESPACE + "." + item for item in ("member_of_pair", "infinite_of_unbounded_pairs")]
    audited += ["W9061561.SuffixTriangleLift.triangular_suffix_progression", "W9061561.SuffixTriangleLift.mirror_good"]
    audited.extend([
        "W9061561.DifferenceSuffix.suffix_iff",
        "W9061561.DifferenceSuffix.universal_extension",
        "W9061561.RegisteredDifferenceSuffix.registered_suffix",
        "W9061561.RegisteredDifferenceSuffix.arbitrary_legal_word_then_one",
        "W9061561.PrefixInterval.interval_in_class",
        "W9061561.SimultaneousSuffix.target_ending_one",
        "W9061561.SimultaneousSuffix.simultaneous",
        "W9061561.CommonCenterFive.joint",
        "W9061561.SuffixCounts.transitions_match_the_digit_rule",
        "W9061561.SuffixCounts.scalar_recurrence",
        "W9061561.SuffixCounts.strict_growth_certificate",
    ])
    lines = ["import TriangularPairs", "import SuffixTriangleLift", "import DifferenceSuffix", "import RegisteredDifferenceSuffix", "import PrefixInterval", "import SimultaneousSuffix", "import CommonCenterFive", "import SuffixCounts", "", "namespace " + NAMESPACE,
             "open OMA.S_oeis_a087597", "set_option maxRecDepth 16384",
             "set_option maxHeartbeats 8000000", ""]
    indices = set()
    for i, m, j, d in rows:
        assert all(type(x) is int and x >= 0 for x in (i, m, j, d))
        assert i not in indices
        indices.add(i)
        assert i * (i + 1) // 2 == m and j * (j + 1) // 2 == d
        name = f"pair_{i}"
        lines.extend([f"theorem {name} : ({m} : ℕ) ∈ a087597Set := by",
                      f"  have hm : triangle {i} = {m} := by decide +kernel",
                      "  rw [← hm]", f"  apply member_of_pair {i} {j}",
                      "  decide +kernel", ""])
        audited.append(NAMESPACE + "." + name)
    lines.extend("#print axioms " + name for name in audited)
    lines.extend(["", "end " + NAMESPACE, ""])
    return "\n".join(lines), audited


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("formal", type=Path)
    parser.add_argument("results", type=Path)
    parser.add_argument("statement", type=Path)
    parser.add_argument("--census", type=Path)
    args = parser.parse_args()
    formal = args.formal.resolve()
    result = args.results.resolve()
    result.mkdir(parents=True, exist_ok=True)
    assert git_sha(formal) == FORMAL and git_sha(formal / ".lake/packages/mathlib") == MATHLIB
    head = git_sha(HERE)
    assert head == os.environ["GITHUB_SHA"]
    version = subprocess.check_output(["lake", "env", "lean", "--version"], cwd=formal, text=True).strip()
    assert "4.33.1" in version and LEAN in version
    source = formal / "OMAStatements/S_oeis_a087597.lean"
    source.parent.mkdir(exist_ok=True)
    source.write_bytes(canonical_definitions(args.statement))
    for module in ("TriangularPairs", "SuffixTriangleLift", "DifferenceSuffix",
                   "RegisteredDifferenceSuffix", "PrefixInterval", "SimultaneousSuffix"):
        shutil.copyfile(HERE / (module + ".lean"), formal / (module + ".lean"))
    shutil.copyfile(HERE / "valuation/CommonCenterFive.lean", formal / "CommonCenterFive.lean")
    shutil.copyfile(HERE / "language/SuffixCounts.lean", formal / "SuffixCounts.lean")
    rows = [CONTROL]
    if args.census:
        census = json.loads(args.census.read_bytes())
        assert census["status"] == "passed" and census["first"] == 529150262213
        assert census["last"] == 1414213562372 and census["checked_indices"] == 885063300160
        rows.extend(census["hits"])
    membership, audited = membership_source(rows)
    (formal / "TriangleMembership.lean").write_text(membership)
    (result / "TriangleMembership.lean").write_text(membership)
    receipt = {"worker_commit": head, "upstream_commit": UPSTREAM, "statement_blob": STATEMENT,
               "formal_conjectures": FORMAL, "mathlib": MATHLIB, "lean": version,
               "run": os.environ["GITHUB_RUN_ID"], "pairs": rows, "steps": [],
               "status": "running", "infinitude_established": False}

    def save():
        (result / "kernel-receipt.json").write_text(json.dumps(receipt, indent=2) + "\n")

    save()
    for module in ["OMAStatements/S_oeis_a087597", "TriangularPairs", "SuffixTriangleLift", "DifferenceSuffix",
                   "RegisteredDifferenceSuffix", "PrefixInterval", "SimultaneousSuffix",
                   "CommonCenterFive", "SuffixCounts", "TriangleMembership"]:
        src = formal / (module + ".lean")
        assert not re.search(r"\b(?:sorry|admit|axiom|unsafe|native_decide)\b", src.read_text())
        target = Path(".lake/build/lib/lean") / (module + ".olean")
        (formal / target.parent).mkdir(parents=True, exist_ok=True)
        command = ["lake", "env", "lean", "-j2", "-o", str(target), module + ".lean"]
        proc = subprocess.run(command, cwd=formal, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
        log = proc.stdout
        print("+", " ".join(command), flush=True)
        print(log, end="", flush=True)
        receipt["steps"].append({"command": command, "source_sha256": hashlib.sha256(src.read_bytes()).hexdigest(),
                                 "stdout": log, "exit": proc.returncode})
        (result / (src.stem + ".log")).write_text(log)
        save()
        if proc.returncode or re.search(r"(?:warning|error):", log):
            raise ValueError("Lean rejected " + module)
    report = {}
    for name in audited:
        pattern = "'" + re.escape(name) + r"' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])"
        match = re.search(pattern, log)
        assert match, name
        used = {a.strip() for a in (match[1] or "").split(",") if a.strip()}
        assert used <= ALLOWED, (name, used)
        report[name] = sorted(used)
    receipt.update(axioms=report, status="passed")
    save()


if __name__ == "__main__":
    main()

