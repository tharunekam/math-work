"""Reproduce the compact certificate in an isolated stock Lean project."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile
from graphlib import TopologicalSorter

LEAN_COMMIT = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
TERMINALS = ("SunOptimalPure", "SunOptimalFirstEven", "SunOptimalSecondEven")
STANDARD_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def source_ids(data):
    header = b"blob " + str(len(data)).encode() + b"\0"
    return hashlib.sha256(data).hexdigest(), hashlib.sha1(header + data).hexdigest()


def module_order(sources):
    graph = {}
    for name, data in sorted(sources.items()):
        imports = re.findall(r"^(?:public )?import\s+lemmas\.(\w+)\s*$", data.decode(), re.M)
        if not set(imports) <= sources.keys():
            raise ValueError(f"Missing a local dependency of {name}")
        graph[name] = imports
    if not set(TERMINALS) <= graph.keys():
        raise ValueError("The archive is missing a terminal module")
    return list(TopologicalSorter(graph).static_order())


def audited_axioms(name, text):
    label = name + ".complete_pair"
    pattern = r"^'" + re.escape(label) + r"' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])$"
    lines = list(re.finditer(pattern, text, re.MULTILINE))
    if len(lines) != 1:
        raise ValueError(f"Missing or ambiguous axiom audit for {label}")
    axioms = {v.strip() for v in (lines[0].group(1) or "").split(",") if v.strip()}
    if not axioms <= STANDARD_AXIOMS:
        raise ValueError(f"Unexpected axioms for {label}: {axioms - STANDARD_AXIOMS}")
    return sorted(axioms)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, default=Path("replay.json"))
    args = parser.parse_args()
    project = Path(__file__).resolve().parent
    target = args.output.resolve()
    if target == project / "receipt.json":
        parser.error("Choose a different output path to preserve the archived receipt")
    result = {"status": "failed", "modules": []}
    try:
        recorded = json.loads((project / "receipt.json").read_text())
        pins = {r["module"]: r["sha256"] for r in recorded["modules"]}
        sources = {p.stem: p.read_bytes() for p in (project / "lemmas").glob("*.lean")}
        if set(pins) != set(sources) or not all(source_ids(v)[0] == pins[n] for n, v in sources.items()):
            raise ValueError("Source files differ from the recorded manifest")
        version = subprocess.check_output(["lean", "--version"], cwd=project, text=True).strip()
        if "version 4.33.1," not in version or LEAN_COMMIT not in version:
            raise ValueError("Expected the stock Lean 4.33.1 release")
        result["lean"] = version
        prefix = Path(subprocess.check_output(["lean", "--print-prefix"], cwd=project, text=True).strip())
        suffix = ".exe" if os.name == "nt" else ""
        lean = prefix / "bin" / ("lean" + suffix)
        checker = prefix / "bin" / ("leanchecker" + suffix)
        with tempfile.TemporaryDirectory() as temp:
            stage = Path(temp)
            (stage / "lemmas").mkdir()
            (stage / "lean-toolchain").write_bytes((project / "lean-toolchain").read_bytes())
            for name, data in sources.items():
                (stage / "lemmas" / (name + ".lean")).write_bytes(data)
            env = {**os.environ, "LEAN_PATH": str(stage), "LEAN_SYSROOT": str(prefix), "LEAN_NUM_THREADS": "1"}
            for name in module_order(sources):
                source = Path("lemmas") / (name + ".lean")
                sha, blob = source_ids(sources[name])
                rec = {"module": name, "sha256": sha, "source_blob": blob, "checks": []}
                result["modules"].append(rec)
                for argv in ([lean, "-j1", "-DwarningAsError=true", "-o", source.with_suffix(".olean"), source],
                             [checker, "-v", "lemmas." + name]):
                    cmd = list(map(str, argv))
                    proc = subprocess.run(cmd, cwd=stage, env=env, text=True, stdout=subprocess.PIPE,
                                          stderr=subprocess.STDOUT)
                    rec["checks"].append({"argv": cmd, "exit_code": proc.returncode, "output": proc.stdout})
                    if proc.returncode:
                        raise RuntimeError(f"{name}: {cmd[0]} exited {proc.returncode}\n{proc.stdout}")
                if "replaying lemmas." + name not in rec["checks"][1]["output"]:
                    raise ValueError(f"Kernel replay did not report {name}")
                if name in TERMINALS:
                    rec["complete_pair_axioms"] = audited_axioms(name, rec["checks"][0]["output"])
                print(name, flush=True)
        result["status"] = "passed"
    except Exception as error:
        result["error"] = str(error)
        print(error, flush=True)
    finally:
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_text(json.dumps(result, indent=2) + "\n")
    return 0 if result["status"] == "passed" else 1


if __name__ == "__main__":
    raise SystemExit(main())
