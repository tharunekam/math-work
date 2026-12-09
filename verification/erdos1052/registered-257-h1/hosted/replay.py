"""Compile and independently replay the H1 research modules after the registered cache restore."""
import datetime
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import time


PENDING = Path("verification/erdos1052/registered-257-h1/session-a94c/pending")
# Dependency order, with the public propositions whose axioms must be available by name.
MODULES = {
    "CofactorArithmetic": ("Level19Numerics", "squareMod_eq residue half_data"),
    "SemiprimeGap": ("Repeated257", "semiprime_successor_square_gap dyadic_cofactor_successor_square_gap level19_semiprime_successor_square_gap"),
    "NoPureSuccessor": ("Repeated257.NoPureSuccessor", "root_successor_not_pure cofactor_successor_not_pure"),
    "SemiprimeResidues": ("Repeated257.SemiprimeResidues", "residues_of_balance residues_of_power level19_successor_residues coprime_half_successors level19_coprime_and_five_excluded"),
    "SmallerRootPrime": ("Repeated257.SmallerRootPrime", "smaller_prime_in_half_successor smaller_prime_outside_exceptional_set"),
    "LargerRootPrime": ("Repeated257.LargerRootPrime", "larger_prime_of_even_multiplicity larger_prime_outside_exceptional_set"),
    "SemiprimeOutsidePrimes": ("Repeated257.SemiprimeOutsidePrimes", "level19_two_outside_primes"),
    "Level19CofactorA94c": ("Level19Cofactor", "oddPart_constraints prime_factor_progression two_distinct_prime_factors"),
    "Level19UnitarySemiprime": ("Repeated257.Level19UnitarySemiprime", "two_new_primes_of_unitary_semiprime"),
}
APPLICATIONS = {"Level19CofactorA94c", "Level19UnitarySemiprime"}
FOUNDATIONS = {"propext", "Classical.choice", "Quot.sound"}


def save(path, data):
    staged = path.with_suffix(".tmp")
    staged.write_text(json.dumps(data, indent=2) + "\n")
    staged.replace(path)


def sha256(path):
    with path.open("rb") as handle:
        return hashlib.file_digest(handle, "sha256").hexdigest()


def query(*args, cwd=None):
    return subprocess.check_output(args, cwd=cwd, text=True).strip()


def parse_axioms(output, names):
    pattern = r"'([^'\n]+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)"
    entries = re.findall(pattern, output)
    if [name for name, _ in entries] != names:
        raise ValueError(f"Incomplete named audit: expected {names}, found {entries}")
    found = {}
    for name, text in entries:
        axioms = sorted(x.strip() for x in text.split(",") if x.strip())
        if set(axioms) - FOUNDATIONS:
            raise ValueError(f"Unexpected axiom in {name}: {axioms}")
        found[name] = axioms
    return found


def run(stage, argv, cwd, env, folder, record, stdin=None):
    stdout = folder / (stage + ".stdout")
    stderr = folder / (stage + ".stderr")
    started = time.monotonic()
    receipt = {"argv": argv, "started_utc": datetime.datetime.now(datetime.timezone.utc).isoformat()}
    if stdin is not None:
        (folder / (stage + ".stdin")).write_text(stdin)
    record["stages"][stage] = receipt
    save(folder / "receipt.json", record)
    with stdout.open("w") as out, stderr.open("w") as err:
        result = subprocess.run(argv, cwd=cwd, env=env, input=stdin, text=True, stdout=out, stderr=err)
    receipt.update(exit_code=result.returncode, elapsed_seconds=round(time.monotonic() - started, 3))
    save(folder / "receipt.json", record)
    if result.returncode:
        for path in (stdout, stderr):
            print("\n".join(path.read_text(errors="replace").splitlines()[-50:]), file=sys.stderr)
        raise subprocess.CalledProcessError(result.returncode, argv)
    return stdout


def main():
    sources, formal, results = map(lambda s: Path(s).resolve(), sys.argv[1:])
    request = json.loads((results / "request.json").read_text())
    pins = json.loads((results / "pins.json").read_text())
    if query("git", "rev-parse", "HEAD", cwd=sources) != request["research_sha"]:
        raise ValueError("Research checkout differs from requested revision")
    if query("git", "rev-parse", "HEAD", cwd=formal) != pins["formal_conjectures"]["rev"]:
        raise ValueError("Formal Conjectures checkout differs from the canonical revision")
    if query("lean", "--version") != pins["lean_version"]:
        raise ValueError("Unexpected Lean release")
    state = {"scope": "Research application replay", **request, "lean": pins["lean_version"],
             "formal": pins["formal_conjectures"]["rev"], "complete": False, "verified_modules": []}
    summary = results / "research-result.json"
    save(summary, state)
    lake_path = query("lake", "env", "printenv", "LEAN_PATH", cwd=formal)
    with tempfile.TemporaryDirectory(prefix="h1-research-", dir=os.environ.get("RUNNER_TEMP")) as name:
        work = Path(name)
        paths = [str(work)] + [str((formal / path).resolve()) for path in lake_path.split(os.pathsep) if path]
        env = {**os.environ, "LEAN_PATH": os.pathsep.join(paths), "LEAN_NUM_THREADS": "1"}
        for module, (namespace, declarations) in MODULES.items():
            src = (PENDING if module in APPLICATIONS else Path("lemmas")) / (module + ".lean")
            folder = results / module
            folder.mkdir()
            source = sources / src
            version = query("git", "rev-parse", "HEAD:" + str(src), cwd=sources)
            if query("git", "hash-object", str(source), cwd=sources) != version:
                raise ValueError(f"Source blob mismatch for {src}")
            shutil.copyfile(source, work / source.name)
            shutil.copyfile(source, folder / source.name)
            names = [f"{namespace}.{decl}" for decl in declarations.split()]
            record = {"module": module, "research_sha": request["research_sha"], "source_path": str(src),
                      "git_blob": version, "source_sha256": sha256(source), "verified": False, "stages": {}}
            save(folder / "receipt.json", record)
            print(f"Compiling {module} from {version}", flush=True)
            flags = ["lean", "-j1", "-DElab.async=false", "-DwarningAsError=true"]
            obj = work / (module + ".olean")
            run("compiler", [*flags, "--root=.", "-o", obj.name, source.name], work, env, folder, record)
            record["object_sha256"] = sha256(obj)
            audit = "import " + module + "\n" + "".join("#print axioms " + n + "\n" for n in names)
            out = run("axioms", [*flags, "--stdin"], work, env, folder, record, audit)
            record["axioms"] = parse_axioms(out.read_text(), names)
            run("kernel", ["leanchecker", "-v", module], work, env, folder, record)
            record["verified"] = True
            save(folder / "receipt.json", record)
            state["verified_modules"].append(module)
            save(summary, state)
    state["complete"] = True
    save(summary, state)


if __name__ == "__main__":
    main()
