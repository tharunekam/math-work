"""Compile a complete source-bound Green H3 geometric tree with pinned Lean."""
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tarfile
import time


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def write(path, data):
    path.write_text(json.dumps(data, indent=2, sort_keys=True) + "\n", encoding="utf-8")


def main():
    here = Path(__file__).resolve().parent
    watch = here.parent / "window-profiles"
    work, receipts = [Path(value).resolve() for value in sys.argv[1:3]]
    profile = int(sys.argv[3]) if len(sys.argv) > 3 else 11
    work.mkdir()
    receipts.mkdir()
    m = json.loads((here / "manifest.json").read_bytes())
    case_file = "case13-for-composition.json" if profile == 13 else "cases.json"
    m.update(json.loads((here / case_file).read_bytes())[str(profile)])
    foundation = m["foundation"]
    site = m["first_red"]
    prefix = f"P{site}Sparse"
    final_module = f"FirstRed{site}Seed"
    plan_name = prefix + "W.json"

    for filename, expected in m["archives"].items():
        require(sha((watch / filename).read_bytes()) == expected, "Archive hash " + filename)
    with tarfile.open(watch / "profiles11-13-progress-0503.tar.gz") as a, \
            tarfile.open(watch / "first-red80-kernel.tar.gz") as b:
        for filename, expected in foundation.items():
            source = a if filename in a.getnames() else b
            data = source.extractfile(filename).read()
            require(sha(data) == expected, filename)
            (work / filename).write_bytes(data)
        old_plan = a.extractfile(plan_name).read() if m["plan_sha256"] else None
    if old_plan is not None:
        require(sha(old_plan) == m["plan_sha256"], "Linux plan SHA")
    adapter = (watch / "FirstRed78Seed.lean").read_text(encoding="utf-8")
    adapter = adapter.replace("78", str(site)).replace("SourceH3.red3", "SourceH3.red" + str(m["source_seed_index"]))
    adapter = adapter.replace("SourceH3.blue3", "SourceH3.blue" + str(m["source_seed_index"])).encode("utf-8")
    require(sha(adapter) == m["adapter_sha256"], "Original finite-state adapter")
    (work / (final_module + ".lean")).write_bytes(adapter)
    renderer = watch / "render_windows.py"
    require(sha(renderer.read_bytes()) == m["renderer_sha256"], "Renderer")
    with tarfile.open(watch / "all-positive-window-witnesses.tar.gz") as witness:
        for name in ["positive_window.cpp", "verify_profile.cpp", f"units/profile{profile}.units",
                     "all-four-window-obstructions.json"]:
            (work / Path(name).name).write_bytes(witness.extractfile(name).read())
    source_file = "proofs/" + m["target"] + ".R1.H3.lean"
    original = (here.parent.parent / "partition" / source_file).read_bytes()
    require(hashlib.sha1(b"blob " + str(len(original)).encode() + b"\0" + original).hexdigest()
            == m["source_input_git"], "Original H3 source")
    records = json.loads((work / "all-four-window-obstructions.json").read_bytes())
    spec = next(case for case in records["source_files"]["H3"]["cases"] if case["profile"] == profile)
    units = work / f"profile{profile}.units"
    require(sha(units.read_bytes()) == spec["unit_sha256"] == m["unit_sha256"], "Seed units")
    signs = [tuple(map(int, line.split())) for line in units.read_text().splitlines()]
    for color, sign in [("red", 1), ("blue", -1)]:
        original_mask = re.findall(rb"^def " + color.encode() + str(m["source_seed_index"]).encode() + rb" : Nat := (0x[0-9a-f]+)$",
                                   original, re.M)
        require(len(original_mask) == 1 and int(original_mask[0], 16) ==
                sum(1 << x for x, value in signs if value == sign), "Original " + color + " seed")

    for stem in ["positive_window", "verify_profile"]:
        subprocess.run(["c++", "-O3", "-std=c++20", str(work / (stem + ".cpp")),
                        "-o", str(work / stem)], check=True)
    trace = work / (prefix + ".trace")
    subprocess.run([work / "positive_window", units, trace, str(m["nodes"]), "probe"], check=True)
    require(sha(trace.read_bytes()) == m["trace_sha256"] == spec["trace_sha256"], "Complete trace")
    with trace.open("rb") as stream:
        checked = subprocess.check_output([work / "verify_profile", units], stdin=stream, text=True)
    require(list(map(int, checked.split())) == [m["nodes"], m["terminal_windows"],
                                                spec["max_red_depth"]], "Independent C++ traversal")
    args = [sys.executable, str(renderer), str(units), str(trace), prefix,
            "--nodes", str(m["parameters"]["nodes"]), "--per-file", str(m["parameters"]["per_file"]),
            "--fast", "--indexed", "--sparse", "--dag", "--output-dir", str(work)]
    subprocess.run(args, check=True)
    plan_bytes = (work / plan_name).read_bytes()
    if old_plan is not None:
        require(plan_bytes == old_plan, "Regenerated plan differs")
    plan = json.loads(plan_bytes)
    require(plan["positions"] == m["nodes"] and plan["source_sha256"] == m["trace_sha256"] and
            plan["kernel_target"] == "OMA.W315FirstRed.Window.Fast." + prefix + ".closed" and
            plan["modules"][-1] == prefix + "Closed", "Wrong generated endpoint")
    modules = {path.stem: path for path in work.glob("*.lean")}
    require((m["modules"] is None or len(plan["modules"]) == m["modules"]) and
            set(modules) == set(plan["modules"]) | {Path(f).stem for f in foundation} |
            {final_module}, "Unexpected generated module inventory")
    if profile == 13:
        with tarfile.open(watch / "profiles11-13-progress-0503.tar.gz") as checkpoint:
            partial = json.load(checkpoint.extractfile("progress.json"))
            prior = partial["plans"][plan_name]
            require(prior["sha256"] == m["plan_sha256"] and len(prior["accepted"]) == 358
                    and len(prior["pending"]) == 6, "Unexpected earlier first-red 82 checkpoint")
            require(set(prior["accepted"]) | set(prior["pending"]) == set(plan["modules"]),
                    "Incomplete original first-red 82 plan")
            for name in prior["accepted"]:
                data = checkpoint.extractfile(name + ".lean").read()
                require(sha(data) == partial["sources"][name]["source_sha256"] and
                        (work / (name + ".lean")).read_bytes() == data,
                        "Regenerated source differs from checked first-red 82 node " + name)

    imports = {}
    for name, path in modules.items():
        imports[name] = set()
        for line in re.findall(r"^import\s+([^\n]+)", path.read_text(), re.M):
            for item in line.split():
                if not item.startswith(("Init.", "Std.", "Lean.")):
                    require(item in modules, name + " requires " + item)
                    imports[name].add(item)

    require(subprocess.check_output(["lean", "--githash"], text=True).strip() ==
            m["compiler_commit"], "Compiler commit")
    version = subprocess.check_output(["lean", "--version"], text=True).strip()
    require("version 4.33.1," in version, "Lean version")
    env = os.environ.copy()
    env["LEAN_PATH"] = str(work)
    package = receipts / "source"
    package.mkdir()
    compiled = {}
    for name, path in modules.items():
        (package / path.name).write_bytes(path.read_bytes())
    (receipts / plan_name).write_bytes(plan_bytes)
    write(receipts / "inputs.json", {"workflow_commit": os.environ.get("GITHUB_SHA"),
          "lean_version": version, "manifest": m, "renderer_command": args,
          "traversal_stdout": checked, "compiler_command_template":
          ["lean", "-j1", "-DwarningAsError=true", "-o", "MODULE.olean", "MODULE.lean"]})
    print(f"Verified both original seed masks, {m['nodes']} trace nodes, and the exact plan. "
          f"Compiling {len(modules)} original and regenerated Lean modules.", flush=True)

    def compile_module(name):
        started = time.monotonic()
        cmd = ["lean", "-j1", "-DwarningAsError=true", "-o", name + ".olean", name + ".lean"]
        result = subprocess.run(cmd, cwd=work, env=env, capture_output=True, text=True)
        audit = {}
        report = {"module": name, "command": cmd, "status": result.returncode,
                  "source_sha256": sha(modules[name].read_bytes()), "stdout": result.stdout,
                  "stderr": result.stderr, "wall_seconds": time.monotonic() - started}
        write(receipts / (name + ".json"), report)
        require(result.returncode == 0 and not result.stderr.strip(), name + " " + str(report))
        audit_pattern = re.compile(r"'([^'\n]+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])")
        cursor = 0
        for match in audit_pattern.finditer(result.stdout):
            require(not result.stdout[cursor:match.start()].strip(), name + " unexpected compiler output")
            require(match[1] not in audit, name + " duplicate axiom report")
            axioms = [] if not match[2] else [word.strip() for word in match[2].split(",")]
            require(set(axioms) <= set(m["allowed_axioms"]), name + " axiom audit")
            audit[match[1]] = axioms
            cursor = match.end()
        require(not result.stdout[cursor:].strip(), name + " unexpected trailing compiler output")
        expected = len(re.findall(r"^#print\s+axioms\s+", modules[name].read_text(), re.M))
        require(len(audit) == expected, name + " missing compiler audit")
        if name == final_module:
            require(m["expected_adapted_theorem"] in audit, "Missing final audited theorem")
        artifact = work / (name + ".olean")
        require(artifact.stat().st_size > 0, "Missing " + str(artifact))
        report.update(olean_sha256=sha(artifact.read_bytes()), axioms=audit)
        write(receipts / (name + ".json"), report)
        return report

    pending = set(modules)
    running = {}
    with ThreadPoolExecutor(max_workers=3) as pool:
        while pending or running:
            for name in sorted(pending):
                if len(running) >= 3:
                    break
                if imports[name] <= compiled.keys():
                    pending.remove(name)
                    running[pool.submit(compile_module, name)] = name
            require(bool(running), "Import cycle")
            done, _ = wait(running, return_when=FIRST_COMPLETED)
            for task in done:
                name = running.pop(task)
                compiled[name] = task.result()
                if len(compiled) % 25 == 0 or name == final_module:
                    print(f"{len(compiled)}/{len(modules)} accepted, last {name}", flush=True)
    require(set(compiled) == set(modules), "Incomplete proof closure")
    # Preserve the entire checked import closure for the subsequent H3 composition.
    objects = sorted(path for path in work.iterdir() if path.name.split(".", 1)[0] in modules and
                     (path.name.endswith((".olean", ".olean.private", ".olean.server", ".ir"))))
    require({path.stem for path in objects if path.suffix == ".olean"} == set(modules), "Missing proof imports")
    with tarfile.open(receipts / "compiled-modules.tar.gz", "w:gz", compresslevel=3) as archive:
        for path in objects:
            archive.add(path, arcname=path.name, recursive=False)
    write(receipts / "summary.json", {"status": "PASSED", "modules": len(compiled),
          "profile": profile, "theorem": m["expected_adapted_theorem"],
          "axioms": compiled[final_module]["axioms"], "compiler": version,
          "trace_nodes": m["nodes"], "source_git_blob": m["source_input_git"],
          "source_role": m["canonical_source_role"], "workflow_commit": os.environ.get("GITHUB_SHA")})


if __name__ == "__main__":
    main()
