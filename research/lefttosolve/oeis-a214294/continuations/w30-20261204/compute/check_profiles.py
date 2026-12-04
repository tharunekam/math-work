"""Isolated strict kernel profiles for arithmetic cuts and sparse RUP propagation."""
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import resource
import time

ROOT = Path("/evidence/formal/compact33/profiles")
SOURCE = ROOT / "Compact33.lean"
CANONICAL = Path("/pinned/oeis-a214294.lean")
FC = Path("/formal")
OUT = Path("/out")
NAMESPACE = "Packing33Pilot"

ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
MATHLIB = "0df444a360eaa60ab8c11dca51a86af692955474"
LEAN_COMMIT = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
FORMAL_COMMIT = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
STATEMENT_COMMIT = "d61454e96eda304c0866bf78fa53f2c8ba011321"
STATEMENT_BLOB = "8e6f47db25dce111b34a67c5e5c0c7e474202d37"


def qualified(name):
    return name if name.startswith("CapDP.") else NAMESPACE + "." + name


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def check_source():
    raw = CANONICAL.read_bytes()
    assert hashlib.sha1(f"blob {len(raw)}\0".encode() + raw).hexdigest() == STATEMENT_BLOB
    assert digest(CANONICAL) == "25bfbaabd622fca54b35b71a17311b81a8c59ce21db9e8dc1223b03ecd8c99f5"
    canonical = raw.decode()
    start = canonical.index("namespace OMA.S_oeis_a214294\n")
    end = canonical.index("/-- The conjecture recorded in A214294:")
    definitions = canonical[start:end]
    target = canonical.split("theorem main : ", 1)[1].split(" := by\n", 1)[0]
    assert target == "∀ n : ℕ, 17 ≤ n → a n = (n ^ 2 - 12) / 5"
    assert all(line.strip() != "sorry" for line in SOURCE.read_text().splitlines())
    return definitions, target


def compile_module(stem, env, canonical=False):
    base = stem.replace("/", "-")
    log, stderr = OUT / (base + ".jsonl"), OUT / (base + ".stderr")
    metrics = OUT / (base + ".time.txt")
    command = ["lean", "-j1", "--json", "-DautoImplicit=false",
               "-DwarningAsError=" + ("false" if canonical else "true"),
               "-DmaxHeartbeats=50000000", "-DmaxRecDepth=65536",
               "-o", stem + ".olean", stem + ".lean"]
    invocation = ["/usr/bin/time", "-v", "-o", str(metrics)] + command
    start = time.monotonic()
    with log.open("w") as stdout, stderr.open("w") as err:
        result = subprocess.run(invocation, cwd=OUT, env=env, stdout=stdout,
                                stderr=err, timeout=180 if canonical else 1800, check=False)
    measured = metrics.read_text() if metrics.exists() else ""
    peak = re.search(r"Maximum resident set size \(kbytes\): (\d+)", measured)
    (OUT / (base + ".command.json")).write_text(json.dumps({
        "command": command, "invocation": invocation, "working_directory": str(OUT),
        "exit_code": result.returncode, "wall_seconds": time.monotonic() - start,
        "peak_rss_kib": int(peak.group(1)) if peak else None,
        "source_sha256": digest(OUT / (stem + ".lean")),
        "stdout_sha256": digest(log), "stderr_sha256": digest(stderr),
        "time_receipt_sha256": digest(metrics) if metrics.exists() else None
    }, indent=2) + "\n")
    print(json.dumps({"module": stem, "exit_code": result.returncode, "elapsed_seconds": time.monotonic() - start}), flush=True)
    result.check_returncode()
    messages = [json.loads(line) for line in log.read_text().splitlines() if line.strip()]
    assert all(m.get("severity") != "error" for m in messages)
    warnings = [m for m in messages if m.get("severity") == "warning"]
    if canonical:
        assert len(warnings) == 1 and "sorry" in str(warnings[0].get("data", "")), warnings
    else:
        assert not warnings, warnings
    assert (OUT / (stem + ".olean")).stat().st_size > 0
    return messages


def main():
    OUT.mkdir(exist_ok=True)
    profile = os.environ["PROFILE"]
    receipt = {"kind": "isolated_kernel_profile", "profile": profile,
        "target": "oeis-a214294", "profile_passed": False, "full_root_accepted": False,
        "official_tools_check_sh_run": False, "evidence_commit": os.environ["EVIDENCE_COMMIT"],
        "checker_sha256": digest(Path(__file__)), "modules": []}
    try:
        definitions, target = check_source()
        manifest = json.loads((ROOT / "profile-manifest.json").read_text())
        receipt["profile_manifest_sha256"] = digest(ROOT / "profile-manifest.json")
        selected = manifest["profiles"][profile]
        assert digest(SOURCE) == "4b4056b5f701f451e99c5465f336a46b403618dda0542552806ff7676e580580"
        for name, expected in manifest["files"].items():
            assert digest(ROOT / name) == expected["sha256"], name
            assert (ROOT / name).stat().st_size == expected["bytes"], name
        packages_path = FC / "lake-manifest.json"
        assert digest(packages_path) == "c8ffc0d59f492007162fe54c68396e4b9f2f305fcf69210a7fbaf0b18fcd8cd9"
        packages = json.loads(packages_path.read_text())["packages"]
        assert next(p["rev"] for p in packages if p["name"] == "mathlib") == MATHLIB
        assert (FC / "lean-toolchain").read_text().strip() == "leanprover/lean4:v4.33.1"
        version = subprocess.check_output(["lean", "--version"], text=True).strip()
        assert "version 4.33.1," in version and "commit " + LEAN_COMMIT + "," in version
        receipt.update(lean_version=version, canonical_target=target,
            canonical_commit=STATEMENT_COMMIT, canonical_blob=STATEMENT_BLOB,
            formal_commit=FORMAL_COMMIT, mathlib_commit=MATHLIB, lean_commit=LEAN_COMMIT)
        for file in ROOT.iterdir():
            if file.is_file():
                shutil.copyfile(file, OUT / file.name)
        paths = [OUT, FC / ".lake/build/lib/lean"]
        paths += [FC / ".lake/packages" / p["name"] / ".lake/build/lib/lean" for p in packages]
        assert (FC / ".lake/packages/mathlib/.lake/build/lib/lean/Mathlib.olean").is_file()
        env = dict(os.environ, LEAN_PATH=":".join(map(str, paths)), LEAN_ABORT_ON_PANIC="1")
        (OUT / "OMAStatements").mkdir(exist_ok=True)
        shutil.copyfile(CANONICAL, OUT / "OMAStatements/S_oeis_a214294.lean")
        compile_module("OMAStatements/S_oeis_a214294", env, canonical=True)
        for stem in ["Compact33"] + selected.get("dependencies", [selected["core"]]) + [selected["control"]]:
            compile_module(stem, env)
            receipt["modules"].append({"module": stem,
                "source_sha256": digest(OUT / (stem + ".lean")),
                "olean_sha256": digest(OUT / (stem + ".olean"))})
        audit = OUT / (selected["audit"] + ".lean")
        names = re.findall(r"^#print axioms ([A-Za-z0-9_.]+)$", audit.read_text(), re.M)
        assert len(names) >= 1 and len(names) == len(set(names))
        messages = compile_module(selected["audit"], env)
        reports = {}
        for full in names:
            pattern = re.compile(r"'" + re.escape(full) + r"' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)")
            matched = [m for msg in messages if (m := pattern.fullmatch(str(msg.get("data", "")).strip()))]
            assert len(matched) == 1, full
            axioms = [a.strip() for a in (matched[0].group(1) or "").split(",") if a.strip()]
            assert set(axioms) <= ALLOWED, (full, axioms)
            reports[full] = axioms
        receipt.update(profile_passed=True, axioms=reports, audit_sha256=digest(audit))
    except Exception as error:
        receipt["error"] = repr(error)
        raise
    finally:
        (OUT / "isolated-profile-receipt.json").write_text(json.dumps(receipt, indent=2) + "\n")
        print(json.dumps(receipt), flush=True)


if __name__ == "__main__":
    main()
