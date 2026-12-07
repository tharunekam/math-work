"""Check the Hall-cardinality-to-matching implication with the pinned public Lean modules."""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import time


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def public_source(path):
    header, declarations = path.read_text().split("\n\n", 1)
    imports = [line.removeprefix("import ") for line in header.splitlines()
               if line.startswith("import ")]
    return ("module\n\n" + "\n".join("public import " + module for module in imports)
            + "\n\n@[expose] public section\n\n" + declarations)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("lean", type=Path)
    parser.add_argument("setup", type=Path, help="Pinned Mathlib public-import setup")
    parser.add_argument("output", type=Path)
    parser.add_argument("--memory-mb", type=int, default=2200)
    args = parser.parse_args()
    root = Path(__file__).resolve().parent
    output = args.output.resolve()
    output.mkdir(parents=True, exist_ok=True)
    lean = args.lean.resolve()
    config = json.loads(args.setup.read_text())
    records = []
    for name in ("HallReflection", "PrimeBitSlots", "Prime59MatchingConditional"):
        source = output / (name + ".lean")
        if name == "Prime59MatchingConditional":
            original = root / source.name
            source.write_bytes(original.read_bytes())
        else:
            original = root.parent / source.name
            source.write_text(public_source(original))
        config["name"] = name
        setup = output / "setup.json"
        setup.write_text(json.dumps(config))
        command = [str(lean), "--setup=setup.json", "-j1", f"-M{args.memory_mb}",
                   "-o", name + ".olean", "-i", name + ".ilean", source.name]
        start = time.monotonic()
        run = subprocess.run(command, cwd=output, text=True, capture_output=True)
        log = run.stdout + run.stderr
        (output / (name + ".log")).write_text(log)
        if run.returncode or "depends on axioms" not in log or "sorryAx" in log:
            raise RuntimeError(f"{name}, exit {run.returncode}\n{log}")
        if name == "Prime59MatchingConditional" and log.strip() != (
            "'PrimeWidth.Conditional59.match111' depends on axioms: "
            "[propext, Classical.choice, Quot.sound]"
        ):
            raise RuntimeError(f"Unexpected axiom report\n{log}")
        public = output / (name + ".olean")
        records.append(dict(module=name, original_sha256=digest(original),
                            compiled_sha256=digest(source), setup_sha256=digest(setup),
                            output_sha256=digest(public), exit_code=run.returncode,
                            seconds=round(time.monotonic() - start, 2), stdout=log))
        config["importArts"][name] = [[str(public)]]
        sidecars = [output / (name + suffix) for suffix in (".ir.sig", ".ir")]
        available = [str(path) for path in sidecars if path.exists()]
        if available:
            config["importArts"][name].append(available)
    print(json.dumps({"base_setup_sha256": digest(args.setup), "runs": records}, indent=2))


if __name__ == "__main__":
    main()
