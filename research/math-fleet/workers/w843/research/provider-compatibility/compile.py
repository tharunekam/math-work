"""Compile the original Jacobsthal import closure under the project's earlier pinned environment."""
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
import json
import os
import re
from pathlib import Path
import subprocess
import sys
import time

KERNEL = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
MATHLIB = "0df444a360eaa60ab8c11dca51a86af692955474"
MAXIMUM_WALL = 4 * 60 * 60


def save(path, value):
    path.write_text(json.dumps(value, indent=2, sort_keys=True) + "\n", encoding="utf-8")


def main():
    project, provider, graph_file, result = map(lambda p: Path(p).resolve(), sys.argv[1:])
    graph = json.loads(graph_file.read_bytes())
    result.mkdir(exist_ok=True, parents=True)
    sources, objects, logs = (result / name for name in ("sources", "objects", "logs"))
    for folder in (sources, objects, logs):
        folder.mkdir(exist_ok=True)
    lean = subprocess.check_output(["lean", "--version"], text=True).strip()
    if "version 4.33.1" not in lean or KERNEL not in lean:
        raise ValueError("release kernel differs")
    installed = subprocess.check_output(
        ["git", "-C", str(project / ".lake/packages/mathlib"), "rev-parse", "HEAD"], text=True
    ).strip()
    if installed != MATHLIB:
        raise ValueError("release Mathlib differs")
    provider_head = subprocess.check_output(["git", "-C", str(provider), "rev-parse", "HEAD"], text=True).strip()
    if provider_head != graph["provider"]:
        raise ValueError("provider checkout differs")
    settings = (provider / "lean/lakefile.lean").read_text(encoding="utf-8")
    if "leanOptions := #[⟨`autoImplicit, false⟩]" not in settings:
        raise ValueError("provider elaboration options changed")
    template = ["lean", "-j1", "-DautoImplicit=false", "--root=" + str(sources), "-o"]
    env = {**os.environ, "LEAN_PATH": str(objects) + os.pathsep + os.environ.get("LEAN_PATH", "")}
    status = {}
    order = graph["topological_order"]
    started = time.monotonic()
    summary = {"provider": provider_head, "lean": lean, "mathlib": MATHLIB,
               "source_graph_sha256": sha256(graph_file.read_bytes()).hexdigest(),
               "provider_options": ["-DautoImplicit=false"], "modules": status, "complete": False,
               "scope": "Original-provider compatibility experiment. Canonical W843 theorem acceptance requires a separate bridge."}

    def compile_module(name):
        meta = graph["modules"][name]
        data = subprocess.check_output(["git", "-C", str(provider), "cat-file", "blob", meta["git_blob"]])
        if sha256(data).hexdigest() != meta["sha256"]:
            raise ValueError("original source hash differs for " + name)
        relative = Path(meta["path"]).relative_to("lean")
        source = sources / relative
        obj = objects / relative.with_suffix(".olean")
        source.parent.mkdir(exist_ok=True, parents=True)
        obj.parent.mkdir(exist_ok=True, parents=True)
        source.write_bytes(data)
        command = [*template, str(obj), str(source)]
        begin = time.monotonic()
        try:
            proc = subprocess.run(command, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                                  cwd=project, env=env, timeout=600)
            body, returncode = proc.stdout, proc.returncode
        except subprocess.TimeoutExpired as failure:
            body, returncode = failure.stdout or b"", None
        (logs / (name + ".log")).write_bytes(body)
        outcome = "compiled" if returncode == 0 else ("timeout" if returncode is None else "diagnostic")
        row = {"status": outcome, "source_sha256": meta["sha256"], "command": command,
               "source_git_blob": meta["git_blob"], "exit": returncode,
               "seconds": round(time.monotonic() - begin, 3),
               "log_sha256": sha256(body).hexdigest(), "warning": b"warning:" in body}
        if returncode == 0:
            row["olean_sha256"] = sha256(obj.read_bytes()).hexdigest()
        else:
            print(name, outcome, body.decode("utf-8", errors="replace")[-3000:], flush=True)
        return name, row

    with ThreadPoolExecutor(max_workers=2) as pool:
        pending = set(order)
        while pending and time.monotonic() - started < MAXIMUM_WALL:
            ready = []
            for name in order:
                if name not in pending:
                    continue
                deps = graph["modules"][name]["provider_dependencies"]
                failed = [d for d in deps if d in status and status[d]["status"] != "compiled"]
                if failed:
                    status[name] = {"status": "blocked_by_import", "dependencies": failed}
                    pending.remove(name)
                elif all(d in status for d in deps):
                    ready.append(name)
                if len(ready) == 2:
                    break
            if not ready:
                if pending:
                    raise ValueError("provider graph has no ready module")
                break
            for name, row in pool.map(compile_module, ready):
                status[name] = row
                pending.remove(name)
            save(result / "compilation.json", summary)
            print("Processed", len(status), "of", len(order), flush=True)
    for name in order:
        if name not in status:
            status[name] = {"status": "unreached_in_wall_budget"}
    summary["root_status"] = {key: status[row["root"]]["status"] for key, row in graph["roots"].items()}
    summary["complete"] = all(value == "compiled" for value in summary["root_status"].values())
    summary["status_counts"] = {key: sum(r["status"] == key for r in status.values())
                                for key in sorted({r["status"] for r in status.values()})}
    if summary["complete"]:
        names = ("OAI.Erdos970.Erdos970Final.erdos_970_quadratic",
                 "OAI.Erdos970.Erdos970Final.erdos_970_iterated_log")
        audit_source = sources / "W843ProviderAudit.lean"
        body = "".join("import " + row["root"] + "\n" for row in graph["roots"].values())
        body += "\n" + "".join("#print axioms " + name + "\n" for name in names)
        audit_source.write_text(body, encoding="utf-8")
        audit = subprocess.run(["lean", "-DwarningAsError=true", "--root=" + str(sources), str(audit_source)],
                               cwd=project, env=env, text=True, encoding="utf-8", capture_output=True)
        (logs / "W843ProviderAudit.log").write_text(audit.stdout + audit.stderr, encoding="utf-8")
        accepted = {}
        for name in names:
            match = re.search("^'" + re.escape(name) +
                              r"' (?:depends on axioms: \[([^]]*)\]|does not depend on any axioms)$",
                              audit.stdout, re.MULTILINE)
            if match:
                accepted[name] = [x.strip() for x in (match[1] or "").split(",") if x.strip()]
        allowed = {"propext", "Quot.sound", "Classical.choice"}
        summary["root_axiom_reports"] = accepted
        summary["complete"] = (audit.returncode == 0 and not audit.stderr and len(accepted) == len(names)
                               and all(not set(row) - allowed for row in accepted.values()))
    save(result / "compilation.json", summary)
    print("Provider compatibility", json.dumps({"roots": summary["root_status"], "counts": summary["status_counts"]}),
          flush=True)
    if not summary["complete"]:
        raise RuntimeError("the immutable provider source closure did not fully compile on the target kernel")


if __name__ == "__main__":
    main()
