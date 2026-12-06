"""Check the original native objects, then compile single-node joins on the identical compiler."""
from hashlib import sha256
from io import BytesIO
import importlib.util
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import time
from zipfile import ZipFile

HERE = Path(__file__).resolve().parent
GENERATED = HERE.parent / "sliced" / "generated"
LOADER = Path("native-loader/research/math-fleet/workers/w843/late-primes/admissible-components/review/windows/check.py").resolve()
KERNEL = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
BAN = re.compile(rb"\b(?:sorry|admit|axiom|unsafe|native_decide|implemented_by)\b")


def digest(raw):
    return sha256(raw).hexdigest()


def main():
    gap = int(sys.argv[1])
    spec = json.loads((HERE / "inputs.json").read_bytes())[str(gap)]
    required_fields = {"run", "job", "artifact", "bytes", "digest", "source_commit"}
    if not required_fields <= spec.keys() or not re.fullmatch(r"[0-9a-f]{40}", spec["source_commit"]):
        raise ValueError("incomplete original artifact identity for case " + str(gap))
    result = Path("joined-results").resolve()
    result.mkdir()
    build = Path(os.environ["RUNNER_TEMP"]) / ("w843-joins-" + str(gap))
    build.mkdir()
    source_copy = result / "sources"
    source_copy.mkdir()
    objects = result / "objects"
    objects.mkdir()
    for path in (result, build):
        if path.exists() and not path.is_dir():
            raise ValueError("unexpected output path")

    def save(name, data):
        (result / name).write_text(json.dumps(data, indent=2) + "\n", encoding="utf-8")

    def gh(endpoint):
        return subprocess.check_output(["gh", "api", "repos/tharunekam/math-work/" + endpoint])

    report = {"gap": gap, "worker_commit": os.environ["GITHUB_SHA"], "complete": False,
              "prerequisite": spec, "reused_objects": {}, "modules": {}}
    try:
        artifact = json.loads(gh("actions/artifacts/" + str(spec["artifact"])))
        if (artifact["digest"], artifact["workflow_run"]["id"], artifact["workflow_run"]["head_sha"]) != (
                spec["digest"], spec["run"], spec["source_commit"]):
            raise ValueError("original artifact identity differs")
        packet = gh("actions/artifacts/" + str(spec["artifact"]) + "/zip")
        if len(packet) != spec["bytes"] or "sha256:" + digest(packet) != spec["digest"]:
            raise ValueError("original ZIP size or digest differs")
        manifest_bytes = (GENERATED / "manifest.json").read_bytes()
        manifest = json.loads(manifest_bytes)
        case = next(row for row in manifest["cases"] if row["gap"] == gap)
        outputs = {entry["name"][:-5]: entry["sha256"] for entry in case["files"]}
        required = {"Component", "Case5Data", "Case5Part000", "Case5", "Case" + str(gap) + "Data"}
        parts = {part["module"]: part for part in case["parts"]}
        unfinished = spec.get("unfinished_original_modules", [])
        order = list(parts)
        if unfinished and (unfinished != order[-len(unfinished):] or len(set(unfinished)) != len(unfinished)):
            raise ValueError("restart requires an exact suffix of the original partition")
        required.update(name for name in parts if name not in unfinished)
        report["unfinished_original_modules"] = unfinished
        with ZipFile(BytesIO(packet)) as z:
            if z.testzip() is not None:
                raise ValueError("original CRC mismatch")
            original = json.loads(z.read("kernel.json"))
            if (original["worker_commit"], original["gap"], original["manifest_sha256"],
                    original["fresh_replay"], original["kernel"]) != (
                    spec["source_commit"], gap, digest(manifest_bytes), "byte-identical", KERNEL):
                raise ValueError("original source or toolchain differs")
            for module in sorted(required):
                checked = original["modules"][module]
                source = z.read("sources/" + module + ".lean")
                if (checked["exit"], checked["stderr"], checked["source_sha256"]) != (0, "", digest(source)):
                    raise ValueError("unaccepted original module " + module)
                if module in outputs and checked["source_sha256"] != outputs[module]:
                    raise ValueError("manifest/source mismatch " + module)
                if any(set(aa) - ALLOWED for aa in checked["axioms"].values()) or "sorryAx" in checked["stdout"] or BAN.search(source):
                    raise ValueError("nonstandard original proof " + module)
                if module in parts and set(checked["axioms"]) != set(parts[module]["declarations"]):
                    raise ValueError("incomplete original frontier declarations in " + module)
                if module + ".olean" not in checked["objects"]:
                    raise ValueError("original object missing " + module)
                for name, expected in checked["objects"].items():
                    if Path(name).name != name or not name.startswith(module + ".olean"):
                        raise ValueError("unexpected object name")
                    obj = z.read("objects/" + name)
                    if digest(obj) != expected:
                        raise ValueError("original object digest mismatch")
                    (build / name).write_bytes(obj)
                report["reused_objects"][module] = checked
        loader_spec = importlib.util.spec_from_file_location("native_loader", LOADER)
        loader = importlib.util.module_from_spec(loader_spec)
        loader_spec.loader.exec_module(loader)
        loader.TEMP = build.parent / ("w843-join-toolchain-" + str(gap))
        loader.TEMP.mkdir()
        lean = loader.toolchain()
        version = subprocess.check_output([str(lean), "--version"], text=True, encoding="utf-8").strip()
        if digest(lean.read_bytes()) != original["compiler_sha256"] or version != original["lean_version"]:
            raise ValueError("original compiler binary differs")
        report["compiler_sha256"] = original["compiler_sha256"]
        report["lean_version"] = version
        print(version, flush=True)
        subprocess.run(["node", str(HERE / "generate.mjs"), str(GENERATED), str(gap), str(build)], check=True)
        modules = (build / "modules.json").read_bytes()
        if modules != (HERE / ("case" + str(gap) + "-modules.json")).read_bytes():
            raise ValueError("independent join reconstruction differs")
        (result / "modules.json").write_bytes(modules)
        resumed = []
        for module in unfinished:
            source = GENERATED / ("case" + str(gap)) / (module + ".lean")
            raw = source.read_bytes()
            if digest(raw) != outputs[module] or BAN.search(raw):
                raise ValueError("unverified continuation source " + module)
            imports = re.findall(r"^import\s+(\S+)\s*$", raw.decode("utf-8"), re.MULTILINE)
            shutil.copyfile(source, build / source.name)
            resumed.append({"module": module, "sha256": outputs[module],
                            "imports": imports, "declarations": parts[module]["declarations"]})
        for part in resumed + json.loads(modules):
            module = part["module"]
            source = build / (module + ".lean")
            raw = source.read_bytes()
            if digest(raw) != part["sha256"] or BAN.search(raw):
                raise ValueError("invalid join source " + module)
            shutil.copyfile(source, source_copy / source.name)
            cmd = [str(lean), "-DwarningAsError=true", "-o", module + ".olean", source.name]
            row = {"command": cmd, "source_sha256": part["sha256"], "imports": part["imports"]}
            report["modules"][module] = row
            begin = time.monotonic()
            proc = subprocess.run(cmd, cwd=build, env={**os.environ, "LEAN_PATH": str(build)},
                                  text=True, encoding="utf-8", capture_output=True, timeout=5400)
            row.update(exit=proc.returncode, seconds=round(time.monotonic() - begin, 3),
                       stdout=proc.stdout, stderr=proc.stderr)
            print(module, "exit", proc.returncode, "seconds", row["seconds"], flush=True)
            print(proc.stdout + proc.stderr, end="", flush=True)
            if proc.returncode or proc.stderr or "sorryAx" in proc.stdout or "warning:" in proc.stdout:
                raise ValueError("ordinary kernel did not accept " + module)
            row["axioms"] = {d: loader.axioms(proc.stdout, d) for d in part["declarations"]}
            if any(set(a) - ALLOWED for a in row["axioms"].values()):
                raise ValueError("unexpected axiom")
            row["objects"] = {}
            for p in build.glob(module + ".olean*"):
                shutil.copyfile(p, objects / p.name)
                row["objects"][p.name] = digest(p.read_bytes())
            if module + ".olean" not in row["objects"]:
                raise ValueError("join did not produce an object")
            save("kernel.json", report)
        expected_modules = set(parts)
        actual_frontier = {name for name in report["reused_objects"] if name in parts}
        actual_frontier.update(name for name in report["modules"] if name in parts)
        if actual_frontier != expected_modules:
            raise ValueError("canonical component lacks a frontier module")
        report["accepted_frontier_modules"] = len(actual_frontier)
        report["accepted_frontier_declarations"] = sum(len(part["declarations"]) for part in parts.values())
        report["complete"] = True
        report["exit"] = 0
    except Exception as error:
        report["error"] = type(error).__name__ + " " + str(error)
        raise
    finally:
        save("kernel.json", report)


if __name__ == "__main__":
    main()
