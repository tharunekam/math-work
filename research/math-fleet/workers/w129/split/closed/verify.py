"""Compile the eight stock-accepted leaves as distinct modules, then close the H4 theorem."""
import hashlib
import json
from pathlib import Path
import re
import shlex
import subprocess
import sys
import tomllib


def digest(data):
    return hashlib.sha256(data).hexdigest()


def checked(argv, cwd, output, timeout=2400):
    print("$", shlex.join(str(a) for a in argv), flush=True)
    with output.open("w") as log:
        proc = subprocess.run(argv, cwd=cwd, stdout=log, stderr=subprocess.STDOUT, timeout=timeout)
    with output.with_suffix(".command.json").open("w") as receipt:
        json.dump({"cwd": str(cwd), "argv": list(map(str, argv)), "exit_code": proc.returncode}, receipt)
    if proc.returncode:
        raise RuntimeError(f"{output.name} exited {proc.returncode}\n{output.read_text()[-7500:]}")


def main():
    evidence, canonical, formal, result = map(lambda arg: Path(arg).resolve(), sys.argv[1:])
    worker = evidence / "research/math-fleet/workers/w129"
    ready = worker / "split/ready"
    assembly = json.loads((worker / "checker/complete-assembly.json").read_text())
    manifest = json.loads((ready / "manifest.json").read_text())
    if manifest["problem"] != assembly["problem"] or assembly["stock_lean_run"] != 47500521802:
        raise ValueError("incorrect source packet or stock checker run")
    result.mkdir(exist_ok=True)
    rows = manifest["reductions"] + manifest["proofs"]
    if len(manifest["reductions"]) != 3 or len(manifest["proofs"]) != 8:
        raise ValueError("expected three reductions and eight leaves")
    if set(assembly["verdicts"]) != {row["path"] for row in rows}:
        raise ValueError("accepted inventory differs from source manifest")
    for row in rows:
        path = Path(row["path"])
        if path.is_absolute() or len(path.parts) != 2 or path.parent.name not in {"proofs", "reductions"}:
            raise ValueError(f"unexpected relative path {path}")
        data = (ready / path).read_bytes()
        accepted = assembly["verdicts"][row["path"]]
        if len(data) != row["bytes"] or digest(data) != row["sha256"] or row["sha256"] != accepted["source_sha256"]:
            raise ValueError(f"accepted source hash differs for {path}")
        if path.parent.name == "reductions":
            dest = canonical / path
            if dest.exists():
                raise ValueError(f"expected source base before {path} was added")
            dest.write_bytes(data)

    lakefile = formal / "lakefile.toml"
    original = lakefile.read_text()
    libs = {lib["name"] for lib in tomllib.loads(original).get("lean_lib", [])}
    if "OMAReductions" in libs:
        raise ValueError("unexpected preconfigured OMA source library")
    library = "OMAReductions"
    (formal / library).mkdir()
    lakefile.write_text(original + '\n[[lean_lib]]\nname = "OMAReductions"\n'
                        'globs = ["OMAReductions.+"]\n'
                        'leanOptions = { autoImplicit = true, relaxedAutoImplicit = true }\n')

    arguments = []
    origins = []
    imports = set()
    for idx, row in enumerate(manifest["proofs"], 1):
        raw = (ready / row["path"]).read_text()
        header, separator, body = raw.partition("\n\n")
        if not separator or not all(line.startswith("import ") for line in header.splitlines()):
            raise ValueError("unexpected accepted leaf header")
        needed = [line.removeprefix("import ") for line in header.splitlines() if line.startswith("import OMAReductions.")]
        if len(needed) != 1:
            raise ValueError("a leaf must import exactly one child reduction")
        imports.add(needed[0])
        namespace = f"W129CheckedCase{idx}"
        theorem = f"{namespace}.OMA.solution"
        target = assembly["verdicts"][row["path"]]["target"]
        # An enclosing namespace is the only change to the original file body.
        source = (header + "\n\nnamespace " + namespace + "\n\n" + body +
                  "\nend " + namespace + "\n\nexample : _root_." + target + " := _root_." + theorem + "\n")
        (formal / f"{namespace}.lean").write_text(source)
        origins.append({"path": row["path"], "accepted_source_sha256": row["sha256"],
                        "namespaced_sha256": digest(source.encode()), "theorem": theorem, "target": target})
        arguments.append("_root_." + theorem)
    if len(imports) != 2:
        raise ValueError("both child reductions must be imported")
    for idx, module in enumerate(sorted(imports), 1):
        checked(["lean", "--run", canonical / "tools/oma_stage.lean", canonical, module], formal,
                result / f"stage-{idx}.log", 180)
    checked(["lake", "build", *sorted(imports)], formal, result / "build-ancestry.log", 1800)

    libdir = formal / ".lake/build/lib/lean"
    for idx in range(1, 9):
        module = f"W129CheckedCase{idx}"
        checked(["lake", "env", "lean", "-o", libdir / f"{module}.olean", f"{module}.lean"],
                formal, result / f"leaf-{idx}.log")
    term = (worker / "split/EightCaseAssembly.lean").read_bytes()
    if digest(term) != assembly["assembly_sha256"]:
        raise ValueError("archived eight-case composition differs")
    closed = "".join(f"import W129CheckedCase{i}\n" for i in range(1, 9)) + term.decode()
    target = "_root_." + assembly["target"]
    closed += (f"\ntheorem W129.finite_h4 : {target} :=\n  W129.eight_cases_suffice\n    " +
               "\n    ".join(arguments) + f"\n\nexample : {target} := _root_.W129.finite_h4\n" +
               "#print axioms _root_.W129.finite_h4\n")
    (formal / "W129Complete.lean").write_text(closed)
    (result / "W129Complete.lean").write_text(closed)
    checked(["lake", "env", "lean", "--json", "-o", libdir / "W129Complete.olean", "W129Complete.lean"],
            formal, result / "closed.log")
    messages = [json.loads(line) for line in (result / "closed.log").read_text().splitlines() if line.strip()]
    infos = [m["data"] for m in messages if m.get("severity") == "information" and isinstance(m.get("data"), str)]
    reports = [s for s in infos if "'W129.finite_h4'" in s and "axiom" in s]
    if len(reports) != 1:
        raise ValueError(f"expected one final axiom report: {reports}")
    match = re.fullmatch(r"'W129\.finite_h4' depends on axioms:\s*\[([^\]]*)\]", reports[0].strip())
    if match:
        axioms = sorted(a.strip() for a in match.group(1).split(",") if a.strip())
    elif reports[0].strip() == "'W129.finite_h4' does not depend on any axioms":
        axioms = []
    else:
        raise ValueError(reports[0])
    if set(axioms) - {"propext", "Classical.choice", "Quot.sound"}:
        raise ValueError(f"unapproved dependency: {axioms}")
    def commit(directory):
        return subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=directory, text=True).strip()
    receipt = {"target": target, "theorem": "W129.finite_h4", "axioms": axioms,
               "canonical_commit": commit(canonical), "formal_conjectures_commit": commit(formal),
               "mathlib_commit": commit(formal / ".lake/packages/mathlib"), "worker_commit": commit(evidence),
               "stock_reference": assembly["stock_lean_run"], "closed_source_sha256": digest(closed.encode()),
               "inputs": origins, "exit_code": 0}
    (result / "closed-receipt.json").write_text(json.dumps(receipt, indent=2) + "\n")
    print(json.dumps(receipt, indent=2))


if __name__ == "__main__":
    main()
