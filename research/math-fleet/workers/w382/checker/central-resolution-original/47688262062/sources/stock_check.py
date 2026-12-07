"""Build the 96 exact width-45 cases from pinned sources with ordinary Lean."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
PIN = "leanprover/lean4:v4.33.1"
COMPILER = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
BASE = json.loads((HERE / "base-inputs.json").read_text())
TABLE = json.loads((HERE / "tables.json").read_text())
GENERATOR = ("bench.py", "beyond48/digits/benchmark.py",
             "beyond48/digits/classify.py", "beyond48/digits/exact24.py")
CUBES = "FourTermInterval.AffineCover.DigitCover.ExactCube"


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def prepare(data, build):
    build.mkdir(parents=True, exist_ok=True)
    sys.path.insert(0, str(data / "adaptive/beyond48/digits"))
    import exact24
    return exact24


def imports(path):
    return re.findall(r"^import (\w+)$", path.read_text(), re.M)


def checked_process(working, log, *args):
    command = ["lean", "+" + PIN, *args]
    log.with_suffix(".command").write_text(" ".join(command) + "\n")
    with log.open("w") as out:
        result = subprocess.run(command, cwd=working, env=os.environ | {"LEAN_PATH": str(working)},
                                stdout=out, stderr=subprocess.STDOUT, timeout=7200)
    if result.returncode:
        raise RuntimeError(f"{log.stem}: {log.read_text()[-5000:]}")
    if re.search(r"(?m)\b(?:warning|error):", log.read_text()):
        raise RuntimeError(f"{log.stem}: {log.read_text()[-2000:]}")


def kernel(build, name):
    source = build / (name + ".lean")
    if re.search(r"\b(?:sorry|admit|native_decide|sorryAx|implemented_by)\b|^\s*axiom\s",
                 source.read_text(), re.M):
        raise ValueError(f"unexpected declaration or tactic in {name}")
    checked_process(build, build / (name + ".log"), "-j1", "-o", name + ".olean", name + ".lean")
    assert (build / (name + ".olean")).stat().st_size > 0


def audit(build, name, declarations):
    audit_file = build / (name + ".lean")
    modules = list(dict.fromkeys(module for module, _ in declarations))
    text = "".join(f"import {module}\n" for module in modules)
    text += "".join(f"#print axioms {decl}\n" for _, decl in declarations)
    audit_file.write_text(text)
    raw = build / (name + ".jsonl")
    checked_process(build, raw, "--json", audit_file.name)
    seen = {}
    for line in raw.read_text().splitlines():
        msg = json.loads(line)
        assert msg["severity"] == "information", msg
        match = re.fullmatch(r"'([^']+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])",
                             msg["data"].strip())
        assert match, msg
        axioms = {x.strip() for x in (match[2] or "").split(",") if x.strip()}
        assert axioms <= ALLOWED and match[1] not in seen, msg
        seen[match[1]] = sorted(axioms)
    assert set(seen) == {decl for _, decl in declarations}
    return seen


def pinned_input(name, prior):
    """Validate the predecessor Git object before applying its accepted Lean 4.33.1 lint repair."""
    relative, expected = BASE[name]
    original = (prior / relative).read_bytes()
    identity = hashlib.sha1(b"blob " + str(len(original)).encode() + b"\0" + original).hexdigest()
    assert identity == expected, name
    if name != "AffineCover":
        return original, original
    before = "cases e : s i <;> by_cases f : i ∈ points r <;> simp [coefficient, e, f]".encode("utf-8")
    assert original.count(before) == 1
    after = before.replace(b"coefficient, e, f", b"coefficient, f")
    return original, original.replace(before, after)


def base_project(data, build, exact):
    from classify import NAMESPACE, ROWS, atom, wrap
    from verify_tables import verify
    assert verify(data / "adaptive/beyond48/classification46.zip") == TABLE
    for name in BASE:
        _, content = pinned_input(name, data)
        (build / (name + ".lean")).write_bytes(content)
    visited = set()

    def build_module(name):
        if name == "Std" or name in visited:
            return
        for dependency in imports(build / (name + ".lean")):
            build_module(dependency)
        kernel(build, name)
        visited.add(name)

    for name in ("DigitClassBase", "ExactExtrema24"):
        build_module(name)
    assert visited == set(BASE), set(BASE) - visited
    names = []
    for first in range(0, len(ROWS), 32):
        name = f"Rows45_{first//32:02d}"
        rows = [atom(i) for i in range(first, min(first + 32, len(ROWS)))]
        (build / (name + ".lean")).write_text(wrap(["DigitClassBase"], NAMESPACE + ".Atoms", rows))
        names.append(name)
    with ThreadPoolExecutor(2) as pool:
        list(pool.map(lambda n: kernel(build, n), names))
    return {"checked_modules": sorted(visited) + names,
            "pinned_generators": {p: sha(data / "adaptive" / p) for p in GENERATOR}}


def check_lane(data, build, exact, lane):
    from tempfile import TemporaryDirectory
    declarations = []
    for n in TABLE["groups"][lane]:
        with TemporaryDirectory() as tmp:
            dest = Path(tmp)
            modules, stats = exact.cube(dest, n)
            for name in modules:
                src = dest / (name + ".lean")
                target = build / src.name
                if name.startswith("Rows45_"):
                    assert target.read_bytes() == src.read_bytes() and target.with_suffix(".olean").is_file()
                else:
                    shutil.copyfile(src, target)
            leaves = [m for m in modules if "Leaf" in m]
            with ThreadPoolExecutor(2) as pool:
                list(pool.map(lambda name: kernel(build, name), leaves))
            root = f"ExactCube{n:02d}"
            kernel(build, root)
            declarations.append((root, f"{CUBES}{n:02d}.finished"))
            print(f"Cube {n}: {stats['ordinary_or_exception_leaves']} leaves", flush=True)
    return {"cubes": TABLE["groups"][lane], "axioms": audit(build, f"CheckGroup{lane:02d}", declarations)}


def assembly(build, exact):
    for n in range(96):
        assert (build / f"ExactCube{n:02d}.olean").is_file()
    (build / "VerifiedExact24.lean").write_text(exact.finish())
    shutil.copyfile(HERE / "Bound46.lean", build / "Bound46.lean")
    for name in ("VerifiedExact24", "Bound46"):
        kernel(build, name)
    prefix = "FourTermInterval.DensitySweep.ExactExtrema24."
    decls = [("VerifiedExact24", prefix + n) for n in ("all24", "bound45", "boundSuffix")]
    decls += [("Bound46", "Erdos142Interval90.upper90_le46")]
    return {"global_upper": 46, "extremal_width": 45, "axioms": audit(build, "CheckFinal", decls)}


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("phase", choices=["base", "group", "join"])
    p.add_argument("prior_worker", type=Path)
    p.add_argument("build", type=Path)
    p.add_argument("--lane", type=int, choices=range(12))
    options = p.parse_args()
    data = options.prior_worker.resolve()
    build = options.build.resolve()
    exact = prepare(data, build)
    version = subprocess.check_output(["lean", "+" + PIN, "--version"], text=True).strip()
    assert "4.33.1" in version and COMPILER in version
    if options.phase == "base":
        result = base_project(data, build, exact)
    elif options.phase == "group":
        assert options.lane is not None
        result = check_lane(data, build, exact, options.lane)
    else:
        result = assembly(build, exact)
    tag = options.phase if options.lane is None else f"group{options.lane:02d}"
    result.update(lean=version, source_commit=os.environ.get("GITHUB_SHA"),
                  prior_commit="ea256c557a19175ef7970286c71faa34f7479641")
    (build / (tag + ".receipt.json")).write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps(result, indent=2), flush=True)


if __name__ == "__main__":
    main()
