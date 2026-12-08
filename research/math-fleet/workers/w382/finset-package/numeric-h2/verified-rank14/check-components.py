"""Replay the population-22 kernel components, including an optional physical or search rank."""
import argparse
import os
from pathlib import Path
import runpy
import subprocess
import tempfile

ROOT = "OMA.Erdos142P22"
INTERVAL = "Erdos142Interval90."
SOURCE_SHA256 = "28dee78f9933f8f2ded86cff8c9164da240933a624010344389ad19d938db7c2"


def extract(lines, rank, stage):
    def index(prefix, after=0):
        return next(i for i in range(after, len(lines)) if lines[i].startswith(prefix))

    def namespace(name, after=0):
        return lines.index(f"namespace {name}\n", after)

    def section(start, end):
        return "".join(lines[start:end])

    def add(name, imports, contents, audits=()):
        prefix = "".join(f"import {module}\n" for module in imports)
        suffix = "".join(f"#print axioms {decl}\n" for decl in audits)
        modules[name] = f"{prefix}noncomputable section\nnamespace {ROOT}\n{contents}{suffix}end {ROOT}\n"

    modules = {}
    direct = namespace(INTERVAL + "DirectTwelve")
    implicit = namespace(INTERVAL + "ImplicitTwelve")
    truth = namespace(INTERVAL + "TruthColumns")
    dictionary = INTERVAL + "TailDictionary"
    data = namespace(dictionary, namespace(dictionary) + 1)
    search = namespace(INTERVAL + "PackedLeft")
    full = namespace(INTERVAL + "PackedLeft.Full")
    add("H2Direct", ["Patched"], section(direct, implicit), [INTERVAL + "DirectTwelve.upper"])
    add("H2Geometry", ["Patched"], section(truth, data), [INTERVAL + "TruthColumns.valid_member"])
    add("H2Bank", ["H2Geometry"], section(data, index("private theorem physical9 :") - 2) + f"end {dictionary}\n")
    add("H2Implicit", ["H2Direct"], section(implicit, implicit + 3) + section(index("def layout ", implicit), truth),
        [INTERVAL + "ImplicitTwelve.from_list"])
    add("H2Search", ["H2Geometry", "H2Implicit"], section(search, full), [INTERVAL + "PackedLeft.by_family"])
    if rank is not None and stage in ("both", "physical"):
        pos = index(f"private theorem physical{rank} :")
        end = lines.index("\n", pos + 1)
        add(f"H2Physical{rank}", ["H2Bank"], section(data, data + 3) + section(pos - 2, end)
            + f"end {dictionary}\n", [dictionary + f".physical{rank}"])
    if rank is not None and stage in ("both", "search"):
        first = index("private theorem checked9 :")
        pos = index(f"private theorem checked{rank} :")
        end = lines.index("\n", pos + 1)
        add(f"H2Rank{rank}", ["H2Bank", "H2Search"], section(full, first - 2) + section(pos - 2, end)
            + f"end {INTERVAL}PackedLeft.Full\n", [INTERVAL + f"PackedLeft.Full.checked{rank}"])
    return modules


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--rank", type=int, choices=range(9, 15))
    parser.add_argument("--stage", choices=("both", "physical", "search"), default="both")
    parser.add_argument("--memory", type=int, default=6096, help="Lean maximum memory in MB")
    parser.add_argument("--timeout", type=int, default=900)
    args = parser.parse_args()
    helpers = runpy.run_path(str(Path(__file__).with_name("check-supported.py")))
    lean = os.environ.get("LEAN", "lean")
    assert helpers["COMPILER"] in subprocess.check_output([lean, "--version"], text=True)
    target = helpers["TARGET"]
    modules = {"Patched": helpers["physical_module"](target, SOURCE_SHA256)}
    modules.update(extract(target.read_text().splitlines(keepends=True), args.rank, args.stage))
    with tempfile.TemporaryDirectory() as work:
        for name, source in modules.items():
            (Path(work) / (name + ".lean")).write_text(source)
            print(name, flush=True)
            subprocess.run([lean, "-DwarningAsError=true", f"-M{args.memory}", "-o", name + ".olean", name + ".lean"],
                           cwd=work, env=dict(os.environ, LEAN_PATH=work), timeout=args.timeout, check=True)


if __name__ == "__main__":
    main()
