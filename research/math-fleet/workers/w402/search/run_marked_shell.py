"""Replay both public soundness proofs and the original 1,049-row distance-six theorem."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess

from run_packed_benchmark import axiom_audit
from run_native_nine import run_command, write_json


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def append_reports(text, names):
    return (text + "\n" + "\n".join("#print axioms " + name for name in names) + "\n").encode()


def build_sources(worker, manifest):
    parent, short, shell, six = [source(worker, row) for row in manifest["original_public_sources"]]
    repairs = json.loads((worker/"checker/marked-interface-repairs.json").read_bytes())["rules"]
    def corrected(raw):
        for old, new in repairs:
            if raw.count(old) > 1:
                raise ValueError("ambiguous original proof repair")
            raw = raw.replace(old, new)
        return raw
    short, shell, six = map(corrected, (short, shell, six))
    marker = "\nnamespace OMA.R_"
    if marker not in parent:
        raise ValueError("the original prerequisite is missing")
    prefix = "\n".join(line for line in parent.rsplit(marker, 1)[0].split("\n")
                       if not line.startswith("import OMAReductions.")).strip() + "\n"

    def interface(full, boundary):
        if full.count(boundary) != 1:
            raise ValueError("one original theorem boundary required: " + boundary)
        part = full.split(boundary, 1)[0]
        body = "\n".join(line for line in part.split("\n") if not line.startswith("import ")).strip()
        return prefix + "\n" + body + "\n"

    numeric = re.search(r"^namespace Erdos64ShellCycles\.ShellDistance6\n[\s\S]*?^end Erdos64ShellCycles\.ShellDistance6$", six, re.M)
    if numeric is None or sha(numeric[0].encode()) != manifest["original_numeric_module_sha256"]:
        raise ValueError("distance-six code differs from the original public file")
    interfaces = [
        interface(shell, "namespace Erdos64ShellCycles.ShellDistance5\n"),
        interface(short, "namespace Erdos64ShortCycles.DirectDistance2\n"),
        "import MarkedGraphKernel\n\n" + numeric[0] + "\n",
    ]
    result = {}
    for row, content in zip(manifest["modules"], interfaces, strict=True):
        raw = append_reports(content, row["exports"])
        if len(raw) != row["bytes"] or sha(raw) != row["sha256"]:
            raise ValueError("reconstructed source changed: " + row["name"])
        result[row["name"]] = raw
    return result


def source(directory, row):
    raw = (directory / row["source"]).read_bytes()
    if sha(raw) != row["sha256"] or ("bytes" in row and len(raw) != row["bytes"]):
        raise ValueError("changed original file: " + row["source"])
    return raw.decode()


def main(worker, work, mathlib, lean_bin, sibling):
    manifest = json.loads((worker / "checker/marked-shell-native.json").read_bytes())
    modules = build_sources(worker, manifest)
    extra = manifest["independent"]
    if subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=sibling).decode().strip() != extra["commit"]:
        raise ValueError("unexpected independent source revision")
    other = source(sibling, extra).encode()
    work.mkdir(exist_ok=True, parents=True)
    receipts = work / "receipts"
    receipts.mkdir(exist_ok=True)
    sources = work / "sources"
    sources.mkdir(exist_ok=True)
    for name, raw in {**modules, "ExponentPairs": other}.items():
        (sources / (name + ".lean")).write_bytes(raw)
    env = dict(os.environ)
    env["PATH"] = str(lean_bin) + os.pathsep + env["PATH"]
    suffix = ".exe" if os.name == "nt" else ""
    lean, lake = [lean_bin / (cmd + suffix) for cmd in ("lean", "lake")]
    version = subprocess.check_output([lean, "--version"], env=env).decode().strip()
    if "4.33.1," not in version or manifest["compiler"] not in version:
        raise ValueError("wrong native Lean compiler")
    actual = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=mathlib).decode().strip()
    if actual != manifest["mathlib"]:
        raise ValueError("wrong Mathlib")
    write_json(receipts / "context.json", {"compiler":version, "mathlib":actual,
               "worker":os.environ.get("GITHUB_SHA"), "original_public_sources":manifest["original_public_sources"],
               "upstream_stock_verdict":False})
    if run_command([lake, "exe", "cache", "get", "Mathlib"], mathlib, receipts / "cache.log", 2400, env):
        return 1
    python = "python" if os.name == "nt" else "python3"
    search = subprocess.check_output([lake, "env", python, "-c", "import os;print(os.environ['LEAN_PATH'])"],
                                     cwd=mathlib, env=env).decode().strip()
    env["LEAN_PATH"] = str(sources) + os.pathsep + search
    declarations = {row["name"]:row["exports"] for row in manifest["modules"]}
    declarations["ExponentPairs"] = extra["exports"]
    results = {}
    for name in ("MarkedGraphKernel", "ShortGraphKernel", "ExponentPairs", "DistanceSixKernel"):
        if name == "DistanceSixKernel" and not results["MarkedGraphKernel"]["accepted"]:
            continue
        log = receipts / (name + ".log")
        command = [lean, "-j1", "-DwarningAsError=true", "-o", name + ".olean", name + ".lean"]
        exit_code = run_command(command, sources, log, 6000 if name == "DistanceSixKernel" else 1500, env)
        raw = log.read_bytes()
        out = raw.decode("utf-8",errors="replace")
        result = {"module":name, "source_sha256":sha((sources/(name+".lean")).read_bytes()),
                  "raw_log_sha256":sha(raw), "accepted":False, "exit":exit_code,
                  "command":json.loads(log.with_suffix(".command.json").read_bytes())}
        if exit_code == 0:
            try:
                result["axioms"] = {key:axiom_audit(out,key) for key in declarations[name]}
                result["olean_sha256"] = sha((sources/(name+".olean")).read_bytes())
                result["accepted"] = True
            except ValueError as error:
                result["audit_error"] = str(error)
        results[name] = result
        write_json(receipts/(name+".receipt.json"),result)
        print("W402_MARKED_SHELL_KERNEL " + json.dumps(result,sort_keys=True),flush=True)
    write_json(receipts/"result.json",results)
    return 0 if len(results)==4 and all(r["accepted"] for r in results.values()) else 1


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("worker","work","mathlib","lean_bin","sibling"):
        parser.add_argument(name,type=Path)
    args = parser.parse_args()
    raise SystemExit(main(*(path.resolve() for path in vars(args).values())))
