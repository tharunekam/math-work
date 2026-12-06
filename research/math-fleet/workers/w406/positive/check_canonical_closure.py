"""Resolve the complete Erdos1052 reduction graph from one immutable canonical tree."""
import argparse
import ast
from collections import defaultdict
from datetime import datetime, timezone
import hashlib
import json
from pathlib import Path
import re
import subprocess

PROBLEM = "Erdos1052.erdos_1052"
TARGET = PROBLEM + ".R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R3.H4.R1.H1.R1.H1.R1.H2.R1.H2"


def git(repo, *args):
    return subprocess.check_output(["git", *args], cwd=repo)


def parser_from_upstream(repo):
    source = (repo / "tools/lint.py").read_text(encoding="utf-8")
    names = {"strip_comments", "hypotheses"}
    body = [node for node in ast.parse(source).body if isinstance(node, ast.FunctionDef) and node.name in names]
    if {node.name for node in body} != names:
        raise ValueError("canonical parser signatures missing")
    environment = {"re": re, "errors": []}
    exec(compile(ast.Module(body=body, type_ignores=[]), "canonical/tools/lint.py", "exec"), environment)
    return environment


def census(repo, output):
    commit = git(repo, "rev-parse", "HEAD").decode().strip()
    rows = git(repo, "ls-tree", "-rz", "HEAD", "--", "proofs", "reductions")
    environment = parser_from_upstream(repo)
    proof = {}
    reductions = defaultdict(list)
    inventory = {}
    counts = defaultdict(int)
    for record in rows.split(b"\0"):
        if not record:
            continue
        metadata, raw_name = record.split(b"\t", 1)
        path = raw_name.decode("utf-8")
        directory, leaf = path.split("/", 1)
        counts[directory] += 1
        name = leaf.removesuffix(".lean")
        if not name == PROBLEM and not name.startswith(PROBLEM + "."):
            continue
        if not leaf.endswith(".lean"):
            continue
        blob = metadata.split()[2].decode()
        data = (repo / path).read_bytes()
        if hashlib.sha1(f"blob {len(data)}\0".encode() + data).hexdigest() != blob:
            raise ValueError("canonical blob mismatch: " + path)
        code = environment["strip_comments"](data.decode("utf-8"))
        if environment["errors"]:
            raise ValueError((path, environment["errors"]))
        if directory == "proofs":
            kinds = re.findall(r"\btheorem\s+OMA\.(solution|disproof)\b", code)
            if len(kinds) != 1:
                raise ValueError(("unrecognized proof declaration", path, kinds))
            proof[name] = kinds[0]
            inventory[path] = {"blob": blob, "declaration": "OMA." + kinds[0]}
        else:
            match = re.fullmatch(r"(.+)\.R(\d{1,2})", name)
            if not match:
                raise ValueError(("unrecognized reduction identifier", path))
            hypotheses = sorted(environment["hypotheses"](code))
            if hypotheses not in ([1, 2], [1, 2, 3], [1, 2, 3, 4]):
                raise ValueError(("unrecognized canonical hypothesis list", path, hypotheses))
            children = [f"{name}.H{n}" for n in hypotheses]
            reductions[match[1]].append((name, children))
            inventory[path] = {"blob": blob, "hypotheses": children}
    cache = {}
    def resolve(name):
        if name not in cache:
            accepted = []
            alternatives = []
            for reduction, children in reductions.get(name, ()):
                states = [resolve(child)["status"] for child in children]
                if all(state == "proved" for state in states):
                    accepted.append(reduction)
                alternatives.append({"reduction": reduction, "children": dict(zip(children, states))})
            polarity = proof.get(name)
            if accepted and polarity == "disproof":
                raise ValueError("inconsistent directly refuted and recursively proved target " + name)
            status = "proved" if polarity == "solution" or accepted else "refuted" if polarity == "disproof" else "open"
            cache[name] = {"status": status, "direct": polarity, "complete_reductions": accepted,
                           "alternatives": alternatives}
        return cache[name]
    chain = [PROBLEM]
    suffix = TARGET[len(PROBLEM):]
    while suffix:
        part = re.match(r"\.R\d+\.H\d+", suffix)
        if not part:
            raise ValueError("malformed worker target")
        chain.append(chain[-1] + part[0])
        suffix = suffix[part.end():]
    ancestors = {name: resolve(name) for name in chain}
    edge_blockers = []
    for parent, child in zip(chain, chain[1:]):
        chosen = [route for route in ancestors[parent]["alternatives"] if child in route["children"]]
        if len(chosen) != 1:
            raise ValueError("worker path is not a registered canonical edge " + child)
        edge_blockers.extend(node for node, state in chosen[0]["children"].items() if state == "refuted")
    settled = [name for name in chain if ancestors[name]["status"] != "open"]
    roots = {name: resolve(name) for name in sorted(proof.keys() | reductions.keys())}
    result = {"canonical": commit, "observed_utc": datetime.now(timezone.utc).isoformat(),
              "target": TARGET, "repository": "lefttosolve2/open-math-agents",
              "directory_trees": {dir: git(repo, "rev-parse", "HEAD:" + dir).decode().strip()
                                  for dir in ("proofs", "reductions")},
              "all_physical_file_counts": dict(counts), "matched_physical_files": inventory,
              "root_prefix_counts": {"proofs": len(proof), "reductions": sum(map(len, reductions.values()))},
              "states": roots, "worker_ancestors": ancestors, "settled_worker_ancestors": settled,
              "refuted_siblings_blocking_worker_route": edge_blockers,
              "canonical_route_open": not settled and not edge_blockers}
    output.write_text(json.dumps(result, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
    print(json.dumps({key: result[key] for key in ("canonical", "root_prefix_counts", "target",
                     "settled_worker_ancestors", "refuted_siblings_blocking_worker_route", "canonical_route_open")}),
          flush=True)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("canonical", type=Path)
    p.add_argument("output", type=Path)
    args = p.parse_args()
    census(args.canonical.resolve(), args.output.resolve())
