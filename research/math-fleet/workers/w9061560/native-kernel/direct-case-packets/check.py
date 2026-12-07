"""Check all independently imported certificates of one exact Green case."""
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from pathlib import Path
import hashlib
import json
import os
import re
import subprocess
import sys
import tarfile
import time


def require(condition, message):
    if not condition:
        raise ValueError(message)


def hash_file(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def write_json(path, value):
    path.write_text(json.dumps(value, sort_keys=True, indent=2) + "\n", encoding="utf8")


def main():
    script_dir = Path(__file__).resolve().parent
    release = json.loads((script_dir / "release.json").read_bytes())
    for name, digest in release["sources"].items():
        require(hash_file(script_dir / name) == digest, f"Source changed: {name}")
    role = int(os.environ["GREEN_ROLE"])
    require(role in (1,2,4), "Only the remaining actual cases are allowed")
    worker = script_dir.parent.parent
    direct = worker / "diagnostics" / "direct-whole" / release["direct_path"]
    single = worker / "diagnostics" / "single-packet-proof" / f"H{role}.lean"
    core = worker / "native-kernel" / "FullChecker.lean"
    work, evidence = [Path(x).resolve() for x in sys.argv[1:]]
    evidence.mkdir()
    compiler = subprocess.check_output(["lean", "--version"], text=True).strip()
    revision = subprocess.check_output(["lean", "--githash"], text=True).strip()
    require("version 4.33.1," in compiler and revision == "819816b2e0a3bf405af45ae5c7af2491d8f5bee6",
            "Compiler differs from the original role")
    subprocess.run(["node", str(script_dir / "split.cjs"), str(role), str(direct), str(single), str(core), str(work)], check=True)
    plan = json.loads((work / "inventory.json").read_bytes())
    expected = release["case_inventories"][str(role)]
    require(plan["guards"] == expected["guards"] and plan["groups"] == expected["shards"] and len(plan["graph"]) == expected["modules"], "Wrong proof size")
    require(plan["original_target"] == expected["original_target"] and plan["source_modules"] == expected["file_hashes"], "Generated sources differ")
    write_json(evidence / "inventory.json", plan)
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    output_pattern = re.compile(r"'([^'\n]+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])")
    env = dict(os.environ, LEAN_PATH=str(work))
    def compile_one(name):
        command = ["lean", "-j1", "-DwarningAsError=true", "-o", name + ".olean", name + ".lean"]
        start = time.monotonic()
        report = {"module": name, "command": command, "source_sha256": hash_file(work / (name + ".lean"))}
        try:
            proc = subprocess.run(command, cwd=work, env=env, capture_output=True, timeout=2400)
            code, out, err = proc.returncode, proc.stdout, proc.stderr
        except subprocess.TimeoutExpired as ex:
            code, out, err = 124, ex.stdout or b"", ex.stderr or b""
            report["watchdog_seconds"] = 2400
        report.update(exit_status=code, seconds=time.monotonic()-start)
        (evidence / (name + ".stdout")).write_bytes(out)
        (evidence / (name + ".stderr")).write_bytes(err)
        write_json(evidence / (name + ".json"), report)
        require(code == 0 and not err.strip(), f"{name} exited {code}: {out[-1500:]!r} {err[-1500:]!r}")
        stdout = out.decode("utf8")
        declarations = {}
        for item in output_pattern.finditer(stdout):
            require(item[1] not in declarations, "Duplicate axiom output " + name)
            declarations[item[1]] = [s.strip() for s in (item[2] or "").split(",") if s.strip()]
        require(not output_pattern.sub("", stdout).strip(), "Unexpected compiler output: " + stdout[-2800:])
        expected = plan["declarations"][name]
        require(set(declarations) == set(expected), "Missing axiom declaration " + name)
        require(all(set(v) <= allowed for v in declarations.values()), "Unexpected axiom " + name)
        obj = work / (name + ".olean")
        require(obj.is_file() and obj.stat().st_size > 0, "Missing kernel object " + name)
        report.update(axioms=declarations, olean_sha256=hash_file(obj), status="KERNEL_ACCEPTED")
        write_json(evidence / (name + ".json"), report)
        return report
    remaining = set(plan["graph"])
    done, active = {}, {}
    with ThreadPoolExecutor(max_workers=3) as pool:
        while remaining or active:
            for name in sorted(remaining):
                if len(active) >= 3:
                    break
                if set(plan["graph"][name]) <= done.keys():
                    remaining.remove(name)
                    active[pool.submit(compile_one, name)] = name
            require(active, "Cycle in the declared proof")
            finished, _ = wait(active, return_when=FIRST_COMPLETED)
            for future in finished:
                name = active.pop(future)
                done[name] = future.result()
                print(f"{len(done)}/{len(plan['graph'])} accepted {name} {done[name]['seconds']:.2f}s", flush=True)
    conclusion = done[plan["root"]]
    theorem = plan["target"]
    require(theorem in conclusion["axioms"], "Exact original case declaration absent")
    summary = dict(status="PASSED", compiler=compiler, compiler_revision=revision, original_git=expected["single_source_git"],
                   theorem=theorem, checked_modules=len(done), checked_original_guards=plan["guards"], upstream_type=plan["original_target"], github_sha=os.environ.get("GITHUB_SHA"), final=conclusion)
    with tarfile.open(evidence / "verified-modules.tar.gz", "w:gz") as archive:
        for path in sorted(work.iterdir()):
            if path.suffix in {".olean", ".lean"}:
                archive.add(path, arcname=path.name)
    summary["source_and_olean_archive_sha256"] = hash_file(evidence / "verified-modules.tar.gz")
    write_json(evidence / "summary.json", summary)
    print(json.dumps(summary, sort_keys=True), flush=True)


if __name__ == "__main__":
    main()
