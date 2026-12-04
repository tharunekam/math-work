"""Compile three conditional packing lemmas and check the axiom reports from Lean."""
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess

SOURCE = Path("/evidence/formal/DisproofBridge.lean")
CANONICAL = Path("/pinned/oeis-a214294.lean")
FC = Path("/formal")
OUT = Path("/out")
NAMESPACE = "OMA.S_oeis_a214294"
NAMES = ["disproof_of_side33_upper_bound", "side33_upper_bound_of_no215", "disproof_of_no215"]
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
MATHLIB = "0df444a360eaa60ab8c11dca51a86af692955474"
LEAN_COMMIT = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
FORMAL_COMMIT = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
STATEMENT_COMMIT = "d61454e96eda304c0866bf78fa53f2c8ba011321"
STATEMENT_BLOB = "8e6f47db25dce111b34a67c5e5c0c7e474202d37"


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def check_source():
    raw = CANONICAL.read_bytes()
    assert hashlib.sha1(f"blob {len(raw)}\0".encode() + raw).hexdigest() == STATEMENT_BLOB
    assert digest(CANONICAL) == "25bfbaabd622fca54b35b71a17311b81a8c59ce21db9e8dc1223b03ecd8c99f5"
    canonical = raw.decode()
    start = canonical.index("namespace " + NAMESPACE + "\n")
    end = canonical.index("/-- The conjecture recorded in A214294:")
    definitions = canonical[start:end]
    assert SOURCE.read_bytes().count(definitions.encode()) == 1
    target = canonical.split("theorem main : ", 1)[1].split(" := by\n", 1)[0]
    assert target == "∀ n : ℕ, 17 ≤ n → a n = (n ^ 2 - 12) / 5"
    assert all(line.strip() != "sorry" for line in SOURCE.read_text().splitlines())
    return definitions, target


def compile_module(stem, env):
    log = OUT / (stem + ".jsonl")
    stderr = OUT / (stem + ".stderr")
    command = ["lean", "-j1", "--json", "-DautoImplicit=false", "-DwarningAsError=true", "-DmaxHeartbeats=1000000",
               "-o", stem + ".olean", stem + ".lean"]
    with log.open("w") as stdout, stderr.open("w") as err:
        result = subprocess.run(command, cwd=OUT, env=env, stdout=stdout, stderr=err, timeout=240, check=False)
    (OUT / (stem + ".command.json")).write_text(json.dumps({
        "command": command, "working_directory": str(OUT), "exit_code": result.returncode,
        "stdout_sha256": digest(log), "stderr_sha256": digest(stderr)
    }, indent=2) + "\n")
    result.check_returncode()
    messages = [json.loads(line) for line in log.read_text().splitlines() if line.strip()]
    assert all(m.get("severity") != "error" for m in messages)
    assert (OUT / (stem + ".olean")).stat().st_size > 0
    return messages


def main():
    OUT.mkdir(exist_ok=True)
    receipt = {"kind": "conditional_research_helpers", "target": "oeis-a214294",
               "full_root_accepted": False, "official_tools_check_sh_run": False,
               "finite_215_exclusion_proved": False, "helper_check_passed": False,
               "source_sha256": digest(SOURCE), "checker_sha256": digest(Path(__file__)),
               "evidence_commit": os.environ["EVIDENCE_COMMIT"], "canonical_commit": STATEMENT_COMMIT,
               "canonical_blob": STATEMENT_BLOB, "formal_commit": FORMAL_COMMIT,
               "mathlib_commit": MATHLIB, "lean_commit": LEAN_COMMIT}
    try:
        definitions, target = check_source()
        receipt["definition_block_sha256"] = hashlib.sha256(definitions.encode()).hexdigest()
        manifest = FC / "lake-manifest.json"
        assert digest(manifest) == "c8ffc0d59f492007162fe54c68396e4b9f2f305fcf69210a7fbaf0b18fcd8cd9"
        packages = json.loads(manifest.read_text())["packages"]
        assert next(p["rev"] for p in packages if p["name"] == "mathlib") == MATHLIB
        assert (FC / "lean-toolchain").read_text().strip() == "leanprover/lean4:v4.33.1"
        version = subprocess.check_output(["lean", "--version"], text=True).strip()
        assert "version 4.33.1," in version and "commit " + LEAN_COMMIT + "," in version
        receipt.update(lean_version=version, canonical_target=target)
        shutil.copyfile(SOURCE, OUT / "DisproofBridge.lean")
        paths = [OUT, FC / ".lake/build/lib/lean"]
        paths += [FC / ".lake/packages" / p["name"] / ".lake/build/lib/lean" for p in packages]
        sentinel = FC / ".lake/packages/mathlib/.lake/build/lib/lean/Mathlib.olean"
        assert sentinel.is_file()
        env = dict(os.environ, LEAN_PATH=":".join(map(str, paths)), LEAN_ABORT_ON_PANIC="1")
        compile_module("DisproofBridge", env)
        no215 = "(∀ F : Finset (Finset (ℕ × ℕ)), IsPacking 33 F → F.card ≠ 215)"
        goal = "¬ (" + target + ")"
        audit = OUT / "BridgeAudit.lean"
        audit.write_text("import DisproofBridge\nopen " + NAMESPACE + "\n"
                         + "example : (a 33 ≤ 214) → " + goal + " := " + NAMES[0] + "\n"
                         + "example : " + no215 + " → a 33 ≤ 214 := " + NAMES[1] + "\n"
                         + "example : " + no215 + " → " + goal + " := " + NAMES[2] + "\n"
                         + "".join("#print axioms " + NAMESPACE + "." + name + "\n" for name in NAMES))
        messages = compile_module("BridgeAudit", env)
        reports = {}
        for name in NAMES:
            full = NAMESPACE + "." + name
            pattern = re.compile(r"'" + re.escape(full) + r"' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)")
            matched = [m for msg in messages if (m := pattern.fullmatch(str(msg.get("data", "")).strip()))]
            assert len(matched) == 1, full
            axioms = [a.strip() for a in (matched[0].group(1) or "").split(",") if a.strip()]
            assert set(axioms) <= ALLOWED, (full, axioms)
            reports[full] = axioms
        receipt.update(helper_check_passed=True, axioms=reports, audit_sha256=digest(audit),
                       olean_sha256=digest(OUT / "DisproofBridge.olean"))
    except Exception as error:
        receipt["error"] = repr(error)
        raise
    finally:
        (OUT / "conditional-helper-receipt.json").write_text(json.dumps(receipt, indent=2) + "\n")
        print(json.dumps(receipt), flush=True)


if __name__ == "__main__":
    main()
