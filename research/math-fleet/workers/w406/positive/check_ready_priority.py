"""Recheck the four-file finite43 submission against current public and fleet ownership."""
import argparse
import ast
import concurrent.futures
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess

from audit_submission_priority import PROBLEM, claims, get, now

ROOT = PROBLEM + ".R1"
def release_targets():
    if os.environ.get("PRIME103_RELEASE") == "yes":
        root = ROOT + ".H1.R1.H1.R1.H1.R1"
        return [("reductions", root), ("proofs", root + ".H3"), ("proofs", root + ".H4")]
    targets = [("proofs", PROBLEM)]
    families = [(ROOT, 4)]
    if os.environ.get("CHILD_RELEASE") == "yes":
        second = ROOT + ".H1.R1"
        families.extend([(second, 4), (second + ".H1.R1", 3)])
    for reduction, count in families:
        targets.append(("reductions", reduction))
        targets.extend(("proofs", f"{reduction}.H{n}") for n in range(1, count + 1))
    return targets


TARGETS = release_targets()
IDS = [name for _, name in TARGETS]
FILES = [f"{directory}/{name}.lean" for directory, name in TARGETS]


def canonical_workers(helper):
    source = helper.read_bytes()
    expected = "f29e2b17c75ab81bd31e45aedbfa398190e29946"
    if hashlib.sha1(f"blob {len(source)}\0".encode() + source).hexdigest() != expected:
        raise ValueError("the W844 tracker scanner differs")
    functions = {"cmd", "git", "capture", "workers"}
    body = [node for node in ast.parse(source.decode()).body
            if isinstance(node, ast.FunctionDef) and node.name in functions]
    if {node.name for node in body} != functions:
        raise ValueError("tracker scanner is absent")
    names = {key.lower(): key for key in IDS}
    pattern = re.compile(r"(?<![A-Za-z0-9_])(?:" + "|".join(map(re.escape, sorted(IDS, key=len, reverse=True)))
                         + r")(?![A-Za-z0-9_]|\.(?:R\d|H\d|variants\b))", re.I)
    env = {"re": re, "json": json, "subprocess": subprocess, "IDS": IDS,
           "pattern": pattern, "names": names, "result": {}}
    exec(compile(ast.Module(body, type_ignores=[]), str(helper), "exec"), env)
    env["workers"]()
    return env["result"]["workers"]


def fork_paths():
    remote = "https://github.com/tharunekam/open-math-agents.git"
    repo = "w406-live-fork"
    subprocess.run(["git", "init", "--bare", "--quiet", "--ref-format=reftable", repo], check=True)
    def git(*args):
        return subprocess.check_output(["git", "-C", repo, *args], encoding="utf-8").strip()
    git("fetch", "--quiet", "--no-tags", "--depth=1", "--filter=blob:none", remote,
        "+refs/heads/*:refs/heads/snap/*")
    refs = [row.split() for row in git("for-each-ref", "--format=%(refname) %(objectname)", "refs/heads/snap").splitlines()]
    observed = {}
    for name, head in refs:
        if head not in observed:
            observed[head] = git("ls-tree", "-r", head, "--", *FILES).splitlines()
    return {"refs": refs, "hits": [[ref, head, observed[head]] for ref, head in refs if observed[head]]}


def site():
    paths = ",".join(FILES)
    base = "https://www.lefttosolve.com/api/"
    output = {"official": {}, "errors": {}}
    for label, route, params in (("signed", "queue", {}), ("pending_excluding_self", "pending", {"by": "tharunekam"}),
                                ("pending_excluding_independent", "pending", {"by": "julianibarz"})):
        try:
            data = get(base + route, {"view": "earliest", "paths": paths, **params})
            if not isinstance(data.get("earliest"), dict):
                raise ValueError("missing earliest map")
            output["official"][label] = data
        except Exception as exc:
            output["errors"][label] = str(exc)
    for label, path, params in (("registered_card", "problems/" + PROBLEM, None),
                                ("registered_desk", "desk/board", {"problem": PROBLEM})):
        try:
            output[label] = get(base + path, params)
        except Exception as exc:
            output["errors"][label] = str(exc)
    return output


def run(helper, output):
    result = {"observed_start": now(), "worker": "research/math-fleet/w406",
              "run": os.environ["GITHUB_RUN_ID"], "files": FILES, "errors": {}}
    jobs = {"site": site, "registry": claims, "workers": lambda: canonical_workers(helper),
            "submission_fork": fork_paths}
    with concurrent.futures.ThreadPoolExecutor(max_workers=4) as pool:
        futures = {pool.submit(function): name for name, function in jobs.items()}
        for future in concurrent.futures.as_completed(futures):
            name = futures[future]
            try:
                result[name] = future.result()
            except Exception as exc:
                result["errors"][name] = str(exc)
            result["observed_end"] = now()
            output.write_text(json.dumps(result, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
    if result["errors"] or result["site"]["errors"]:
        raise RuntimeError("incomplete live priority response; complete and failed sources are in the receipt")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("w844_helper", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    run(args.w844_helper.resolve(), args.output.resolve())
