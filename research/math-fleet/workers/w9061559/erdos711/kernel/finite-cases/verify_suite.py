"""Regenerate and kernel-check several finite Hall obstructions in a single Lean invocation.

Run from any directory as
  python3 verify_suite.py /path/to/lean 29 30 31 100 197 200

Each source is regenerated from its witness and its bytes are compared with the
committed module. The generic modules and case modules are put in dependency
order in a fresh Init-only file. Only their individual import lines are removed.
"""
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
PIN = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
PERMITTED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def sha256(data):
    return hashlib.sha256(data).hexdigest()


def source_body(source, imports):
    lines = source.decode().splitlines(keepends=True)
    assert [line.strip() for line in lines if line.startswith("import ")] == imports
    assert not re.search(r"\b(?:sorry|admit|axiom|unsafe)\b", source.decode())
    return "".join(line for line in lines if not line.startswith("import "))


def main():
    lean = str(Path(sys.argv[1]).resolve())
    cases = [int(arg) for arg in sys.argv[2:]]
    assert cases and len(cases) == len(set(cases))
    version = subprocess.check_output([lean, "--version"], text=True).strip()
    assert PIN in version
    sources = {}
    base = []
    for name, imports in [("HallCertificate", ["import Init"]),
                          ("ProgressionCertificate", ["import HallCertificate"])]:
        file = ROOT / f"{name}.lean"
        data = file.read_bytes()
        sources[file.name] = sha256(data)
        base.append(source_body(data, imports))
    generic = ["WindowCertificate.noTupleOfCertificate", "WindowCertificate.coverProgression"]
    base.extend("#print axioms " + decl + "\n" for decl in generic)
    records = {}
    with TemporaryDirectory() as directory:
        work = Path(directory)
        for n in cases:
            witness = HERE / f"witness-{n}.json"
            contents = witness.read_bytes()
            w = json.loads(contents)
            assert w["n"] == n
            generated = work / f"Hall{n}.lean"
            subprocess.run([sys.executable, str(ROOT / "generate_hall_case.py"),
                            str(witness), str(generated)], check=True)
            source = generated.read_bytes()
            assert source == (HERE / generated.name).read_bytes()
            base.append(source_body(source, ["import ProgressionCertificate"]))
            sources[generated.name] = sha256(source)
            records[n] = {
                "n": n, "m": str(w["offset"]), "failed_open_length": w["slots"] + 1,
                "minimum_open_length_at_least": w["slots"] + 2, "rows": len(w["rows"]),
                "positions": len(w["neighbor_positions"]), "input_json_sha256": sha256(contents),
            }
        suite = work / "Suite.lean"
        suite.write_text("import Init\n\n" + "\n".join(base))
        command = [lean, "-j1", "-M700", "-o", "Suite.olean", suite.name]
        result = subprocess.run(command, cwd=work, env={**os.environ, "LEAN_PATH": str(work)},
                                capture_output=True, text=True)
        if result.returncode:
            print(result.stdout + result.stderr, file=sys.stderr)
            raise SystemExit(128 - result.returncode if result.returncode < 0 else result.returncode)
        lines = result.stdout.splitlines()
        assert not result.stderr and (work / "Suite.olean").is_file()
        for n, record in records.items():
            prefix = f"WindowCertificate.Case{n}."
            decls = generic + [prefix + "no_tuple", prefix + "minimum_length_bound"]
            audits = {}
            for decl in decls:
                line, = [line for line in lines if "'" + decl + "'" in line]
                axioms = re.fullmatch(r"'[^']+' depends on axioms: \[([^\]]*)\]", line)
                assert line.endswith("does not depend on any axioms") or (
                    axioms and set(axioms.group(1).split(", ")) <= PERMITTED_AXIOMS)
                audits[decl] = line
            record.update(type="standalone bundled Lean kernel verification of finite Erdos 711 lower bounds",
                          official_catalog_checker=False, lean=version, command=command, exit_code=0,
                          suite_cases=cases, suite_sha256=sha256(suite.read_bytes()), sources=sources,
                          stdout_sha256=sha256(result.stdout.encode()), audit=audits)
            (HERE / f"verified-{n}.json").write_text(json.dumps(record, indent=2) + "\n")
            print(n, record["minimum_open_length_at_least"], flush=True)


if __name__ == "__main__":
    main()
