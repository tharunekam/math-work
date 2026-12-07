"""Compile the chain classification against the exact upstream A087597 definitions."""

import hashlib
import json
import os
import re
import subprocess
import sys
from pathlib import Path

packet = Path(__file__).resolve().parent
worker = packet.parent
formal, upstream, results = (Path(arg).resolve() for arg in sys.argv[1:])
module_root = formal / ".a087597-check" / "lib" / "lean"
module_root.mkdir(parents=True, exist_ok=True)
statement = "OMAStatements/S_oeis_a087597"
expected_sha = "e2243da71d74f9d226d6259c76ccd6c236c9097fdce10708809a3e718b75855c"
formal_sha = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
upstream_sha = "997928d93fc1e23fe4f786e20b162f2d22330dcb"
allowed = {"propext", "Classical.choice", "Quot.sound"}
modules = {
    statement: (upstream / "statements" / "oeis-a087597.lean", ["Mathlib"], []),
    "Prefix": (worker / "Prefix.lean", ["Init"], ["A087597.Prefix.exact_gap"]),
    "Consecutive": (worker / "Consecutive.lean", ["Init"], [
        "A087597.Consecutive.table_exact", "A087597.Consecutive.term_table_exact",
    ]),
    "ChainClassification": (packet / "ChainClassification.lean", ["Prefix", "Consecutive"], [
        "A087597.ChainClassification.triangular_chain_candidates",
        "A087597.ChainClassification.terminal_classification", "A087597.ChainClassification.chain_iff",
    ]),
    "CanonicalChains": (packet / "CanonicalChains.lean", [
        "ChainClassification", "OMAStatements.S_oeis_a087597",
    ], ["A087597.CanonicalChains.canonical_two_extensions"]),
}
def sha(data):
    return hashlib.sha256(data).hexdigest()

def git_head(repo):
    return subprocess.check_output(["git", "-C", str(repo), "rev-parse", "HEAD"], text=True).strip()

def require(condition, message):
    if not condition:
        raise RuntimeError(message)

require(git_head(formal) == formal_sha, "unexpected FormalConjectures commit")
require(git_head(upstream) == upstream_sha, "unexpected catalog commit")
catalog = json.loads((upstream / "data" / "catalog.json").read_bytes())
require(catalog["meta"]["upstreamCommit"] == formal_sha, "catalog toolchain mismatch")
release_rev = subprocess.check_output(["lake","env","lean","--githash"],cwd=formal,text=True).strip()
require(release_rev == "819816b2e0a3bf405af45ae5c7af2491d8f5bee6", "unexpected Lean commit")

# Lake provides every pinned dependency's library. Prepend the namespace root containing
# only .oleans generated in this invocation and keep the Lake configuration for each call.
prefix = 'export LEAN_PATH="$1${LEAN_PATH:+:$LEAN_PATH}"; shift; exec lean "$@"'
report = {"worker_commit": os.environ["GITHUB_SHA"], "catalog_commit": upstream_sha,
          "formal_conjectures_commit": formal_sha, "lean_commit": release_rev,
          "mathlib_commit": "0df444a360eaa60ab8c11dca51a86af692955474", "modules": []}
completed = set()
for module, (src, imports, expected) in modules.items():
    data = src.read_bytes()
    text = data.decode("utf-8")
    digest = sha(data)
    if module == statement:
        require(digest == expected_sha, "the upstream statement digest changed")
    else:
        require(not re.search(r"\b(?:sorry|admit|axiom|unsafe|native_decide|implemented_by|extern)\b", text),
                f"unexpected declaration or proof placeholder in {module}")
    require(re.findall(r"^import\s+(\S+)\s*$", text, re.M) == imports, f"unexpected imports in {module}")
    module_source = formal / (module + ".lean")
    module_source.parent.mkdir(parents=True, exist_ok=True)
    module_source.write_bytes(data)
    output = module_root / (module + ".olean")
    output.parent.mkdir(parents=True, exist_ok=True)
    args = ["-j2"] + ([] if module == statement else ["-DwarningAsError=true"])
    args.extend(["-o", str(output), module + ".lean"])
    cmd = ["lake", "env", "bash", "-c", prefix, "chain-check", str(module_root), *args]
    record = dict(source=module, sha256=digest, command=cmd, accepted=False)
    needed = {name for name in imports if name not in {"Init","Mathlib"}}
    if not needed <= completed:
        record["reason"] = "A prerequisite failed its own check"
    else:
        result = subprocess.run(cmd, cwd=formal, capture_output=True, text=True)
        record.update(exit_status=result.returncode, stdout=result.stdout, stderr=result.stderr)
        if result.returncode == 0 and output.is_file():
            record["olean_sha256"] = sha(output.read_bytes())
            # The exact upstream statement contains its unproved catalog declaration.
            # Only the independent research theorems are subject to the following reports.
            found = {}
            unexpected = []
            if expected:
                for line in (result.stdout + result.stderr).splitlines():
                    match = re.fullmatch(r"'([^']+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])", line)
                    if not match or match[1] in found:
                        unexpected.append(line)
                        continue
                    found[match[1]] = [a.strip() for a in (match[2] or "").split(",") if a.strip()]
            record.update(axioms=found, unexpected_output=unexpected)
            record["accepted"] = (not unexpected and set(found) == set(expected)
                                  and all(set(ax) <= allowed for ax in found.values()))
            if record["accepted"]:
                completed.add(module.replace("/", "."))
    report["modules"].append(record)
    (results / "canonical-chains-receipt.json").write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps(record, ensure_ascii=False), flush=True)
sys.exit(0 if len(completed) == len(modules) else 1)
