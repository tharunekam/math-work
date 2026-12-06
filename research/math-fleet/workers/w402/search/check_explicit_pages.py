"""Rebuild a distance theorem, check contiguous row pages in parallel, and join its exact signature."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess

from paired_distance import prepare
from packed_tables import pack_tables
from run_native_nine import run_command, write_json
from run_packed_benchmark import axiom_audit


def digest(data):
    return hashlib.sha256(data).hexdigest()


def stage(worker, work, distance, manifest):
    original = work / "original"
    original.mkdir(parents=True, exist_ok=True)
    record, _ = prepare(worker, original, distance)
    recoded = original / "ExplicitFields.lean"
    subprocess.run(["node", worker / "search/direct_positions.mjs",
                    original / (record["module"] + ".lean"),
                    worker / f"search/certificates/near-distance{distance}.json.gz",
                    recoded, worker / "checker/explicit-positions.json", str(distance)],
                   check=True, timeout=600)
    source, _ = pack_tables(recoded.read_bytes().decode("utf-8"))
    numerical = next(r for r in manifest["numerical_sources"] if r["distance"] == distance)
    if digest(source.encode()) != numerical["direct_packed_sha256"]:
        raise ValueError("direct table reproduction differs")
    dependency = "PairedCore4" if distance == 4 else "PairedCore"
    constructor = "sharedAutomaticActions" if distance == 4 else "sharedRanklessActions"
    old = constructor + " i r.pivot r.neighborhoods r.seen"
    if not source.startswith("import " + dependency + "\n") or source.count(old) != 1:
        raise ValueError("unexpected original dependency or row decoder")
    source = source.replace("import " + dependency + "\n", "import ExplicitGraphCore\n", 1)
    source = source.replace(old, old.replace("r.neighborhoods r.seen", "r.neighborhoods r.matrix r.seen"))
    target = next(r for r in manifest["targets"] if r["distance"] == distance)
    if digest(source.encode()) != target["sha256"] or len(source.encode()) != target["bytes"]:
        raise ValueError("complete regenerated theorem differs from the audited original")
    original_source = work / f"ExplicitDistance{distance}.lean"
    original_source.write_bytes(source.encode())
    for name, checksum in {**manifest["compiled_graph_helper_sources"],
                           "ExplicitGraphCore": manifest["explicit_generic_source_sha256"]}.items():
        folder = "explicit" if name == "ExplicitGraphCore" else "lean"
        raw = (worker / folder / (name + ".lean")).read_bytes()
        if digest(raw) != checksum:
            raise ValueError("graph helper differs: " + name)
        (work / (name + ".lean")).write_bytes(raw)
    return source, target


def split_pages(source, distance, target, *, namespace=None, prefix=None):
    if namespace is None:
        namespace = f"Erdos64BoundedCycles.LocalDistance{distance}"
    if prefix is None:
        prefix = f"ExplicitD{distance}"
    header = "\nnamespace " + namespace + "\n\nopen SimpleGraph\n\n"
    end = "\nend " + namespace + "\n"
    marker = ("set_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\n"
              "private theorem page")
    start = source.index(marker)
    join = source.index("private theorem allRows")
    body = source[start:join]
    fragments = re.findall(re.escape(marker) + r"(\d+) : Segment (\d+) (\d+) :=\n"
                           r"  ([^\n]+)\n\n", body)
    raw_fragments = [marker + f"{i} : Segment {a} {n} :=\n  {tactic}\n\n"
                     for i, a, n, tactic in fragments]
    if "".join(raw_fragments) != body:
        raise ValueError("unexpected page theorem format")
    if "namespace " + namespace + "\n" not in source[:start]:
        raise ValueError("wrong namespace")
    modules = {prefix + "Data": re.sub(r"(?m)^private ", "", source[:start]) + end}
    imports = []
    groups = {}
    offset = 0
    for ix, ((label, a, n, _), raw) in enumerate(zip(fragments, raw_fragments)):
        a, n = int(a), int(n)
        if int(label) != ix or a != offset or n <= 0 or n > 1024:
            raise ValueError("non-contiguous pages")
        offset += n
        slot = a // 1024
        if (offset - 1) // 1024 != slot:
            raise ValueError("ground page crosses its contiguous chunk")
        groups.setdefault(slot, []).append(raw.replace("private theorem", "theorem", 1))
    if offset != target["rows"]:
        raise ValueError("row census differs")
    for slot, chunks in groups.items():
        name = prefix + "Page" + str(slot)
        imports.append(name)
        modules[name] = "import " + prefix + "Data\n" + header + "".join(chunks) + end
    modules[prefix + "Join"] = "".join("import " + n + "\n" for n in imports) + header + source[join:]
    return modules, imports


def main(worker, work, mathlib, lean_bin, distance, clustered=False):
    work.mkdir(parents=True, exist_ok=True)
    receipts = work / "receipts"
    receipts.mkdir(exist_ok=True)
    manifest = json.loads((worker / "checker/explicit-positions.json").read_bytes())
    source, target = stage(worker, work, distance, manifest)
    if clustered:
        original = work / f"ExplicitDistance{distance}.lean"
        rendered = work / f"ClusteredDistance{distance}.lean"
        pins = worker / "checker/clustered-positions.json"
        audit = subprocess.run(["node", worker / "search/clustered_tables.mjs", original, rendered, pins, str(distance)],
                               check=True, capture_output=True, timeout=300)
        (receipts / "clustered-lookup.json").write_bytes(audit.stdout)
        target = next(row for row in json.loads(pins.read_bytes())["targets"] if row["distance"] == distance)
        new = rendered.read_bytes()
        if digest(original.read_bytes()) != target["original_sha256"] or digest(new) != target["sha256"]:
            raise ValueError("clustered graph checksum changed")
        original.write_bytes(new)
        source = new.decode("utf-8")
    modules, pages = split_pages(source, distance, target)
    for name, text in modules.items():
        (work / (name + ".lean")).write_bytes(text.encode())
    suffix = ".exe" if os.name == "nt" else ""
    lean, lake = [lean_bin / (name + suffix) for name in ("lean", "lake")]
    env = dict(os.environ)
    env["PATH"] = str(lean_bin) + os.pathsep + env["PATH"]
    version = subprocess.check_output([lean, "--version"], env=env).decode().strip()
    revision = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=mathlib).decode().strip()
    if ("4.33.1," not in version or "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" not in version or
            revision != "0df444a360eaa60ab8c11dca51a86af692955474"):
        raise ValueError("pinned compiler or Mathlib differs")
    context = {"worker": subprocess.check_output(["git","rev-parse","HEAD"],cwd=worker).decode().strip(),
               "source": target, "version": version, "mathlib": revision, "pages": pages}
    write_json(receipts / "context.json", context)
    print("W402_PAGE_CONTEXT " + json.dumps(context, sort_keys=True), flush=True)
    imports = re.findall(r"^import (Mathlib\.\S+)$", (work / "ExplicitGraphCore.lean").read_text(encoding="utf-8"), re.M)
    if not imports:
        raise ValueError("missing graph imports")
    if run_command([lake, "exe", "cache", "get", *imports], mathlib, receipts / "cache.log", 1800, env):
        return 1
    py = "python" if os.name == "nt" else "python3"
    system_path = subprocess.check_output([lake,"env",py,"-c","import os;print(os.environ['LEAN_PATH'])"],
                                          cwd=mathlib, env=env).decode().strip()
    env["LEAN_PATH"] = str(work) + os.pathsep + system_path

    def compile_one(name):
        path = work / (name + ".lean")
        log = receipts / (name + ".log")
        status = run_command([lean, "-j1", "-o", name + ".olean", path.name], work, log, 2700, env)
        result = {"module": name, "source_sha256": digest(path.read_bytes()), "exit": status,
                  "command": json.loads(log.with_suffix(".command.json").read_bytes()), "accepted": False}
        if status == 0:
            try:
                output = log.read_bytes().decode("utf-8", errors="replace")
                if re.search(r"(?im)^.*?warning:", output):
                    raise ValueError("unexpected warning")
                result["axioms"] = ({target["full_target"]: axiom_audit(output, target["full_target"])}
                                    if name.endswith("Join") else {})
                result["olean_sha256"] = digest((work / (name + ".olean")).read_bytes())
                result["accepted"] = True
            except ValueError as error:
                result["audit_error"] = str(error)
        write_json(receipts / (name + ".receipt.json"), result)
        print("W402_PAGE_RESULT " + json.dumps(result, sort_keys=True), flush=True)
        return result["accepted"]

    prefix = f"ExplicitD{distance}"
    for name in ["BitParallelReach", "BitTriangle", "ExplicitGraphCore", prefix + "Data"]:
        if not compile_one(name):
            return 1
    with ThreadPoolExecutor(max_workers=min(3, os.cpu_count() or 1)) as pool:
        passed = list(pool.map(compile_one, pages))
    if not all(passed) or not compile_one(prefix + "Join"):
        return 1
    object_files = {}
    for name in ["BitParallelReach", "BitTriangle", "ExplicitGraphCore", *modules]:
        for suffix in (".olean", ".olean.private", ".olean.server", ".ir", ".ilean"):
            item = work / (name + suffix)
            if item.is_file():
                object_files[item.name] = digest(item.read_bytes())
    write_json(receipts / "object-files.json", object_files)
    return 0


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("worker", "work", "mathlib", "lean_bin"):
        parser.add_argument(name, type=Path)
    parser.add_argument("distance", type=int, choices=(2, 3, 4, 5, 6))
    parser.add_argument("--clustered", action="store_true")
    args = parser.parse_args()
    raise SystemExit(main(args.worker.resolve(), args.work.resolve(), args.mathlib.resolve(),
                         args.lean_bin.resolve(), args.distance, args.clustered))
