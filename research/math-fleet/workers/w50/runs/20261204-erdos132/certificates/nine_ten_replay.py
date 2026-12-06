"""Reproduce the W50 geometric kernel and inventory a potential upstream single-file proof."""
import argparse
from collections import defaultdict
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess
import sys

WORKER = "6e8fa2541f4853486857130c5bc82f5bd4694909"
FORMAL = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
MATHLIB = "0df444a360eaa60ab8c11dca51a86af692955474"
KERNEL = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
PACKET = Path("research/math-fleet/workers/w50/runs/20261204-erdos132")
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
DECLS = ("Erdos132.NineTenComplete.classify", "Erdos132.NineTenComplete.nine_and_ten")


def git(path, *args):
    return subprocess.check_output(["git", "-C", str(path), *args], text=True).strip()


def report(data):
    print(json.dumps(data, indent=2, ensure_ascii=False))


def replay(args):
    worker, formal, out = (p.resolve() for p in (args.worker, args.formal, args.output))
    for path, expected in ((worker, WORKER), (formal, FORMAL), (formal/".lake/packages/mathlib", MATHLIB)):
        if git(path, "rev-parse", "HEAD") != expected:
            raise ValueError("checkout has the wrong source pin: " + str(path))
    packet = worker/PACKET
    certs = packet/"certificates"
    manifest = certs/"nine-ten-checked-release.json"
    records = json.loads(manifest.read_bytes())["artifacts"]
    if len(records) != 13 or len({r["id"] for r in records}) != 13:
        raise ValueError("release lacks thirteen distinct providers")
    version = subprocess.check_output(["lake", "env", "lean", "--version"], cwd=formal, text=True)
    if KERNEL not in version or "4.33.1" not in version:
        raise ValueError("wrong Lean compiler: " + version)
    out.parent.mkdir(parents=True, exist_ok=True)
    cmd = ["lake", "env", sys.executable, str(certs/"assemble_nine_ten.py"),
           str(manifest), str(out), str(packet)]
    subprocess.run(cmd, cwd=formal, check=True)
    actual = {}
    for decl in DECLS:
        log = (out/"NineTenComplete.log").read_text()
        query = re.search(r"^'" + re.escape(decl) + r"' depends on axioms: \[([^\]]*)\]$", log, re.M)
        if not query:
            raise ValueError("missing final kernel declaration: " + decl)
        axioms = set(query.group(1).split(", "))
        if not axioms <= AXIOMS:
            raise ValueError("unapproved axiom: " + repr(axioms - AXIOMS))
        actual[decl] = sorted(axioms)
    report({"worker": WORKER, "formal": FORMAL, "mathlib": MATHLIB, "lean": version.strip(),
            "artifact_ids": [r["id"] for r in records], "declarations": actual, "exit": 0})


def uncomment(text):
    """Keep line boundaries and quoted strings; remove nested Lean comments."""
    out = []
    depth = 0
    i = 0
    while i < len(text):
        if text.startswith("/-", i):
            depth += 1
            out.append(" ")
            i += 2
        elif depth and text.startswith("-/", i):
            depth -= 1
            i += 2
        elif depth:
            if text[i] == "\n":
                out.append("\n")
            i += 1
        elif text.startswith("--", i):
            i = text.find("\n", i)
            if i < 0:
                break
        elif text[i] == '"':
            start = i
            i += 1
            while i < len(text):
                if text[i] == "\\":
                    i += 2
                elif text[i] == '"':
                    i += 1
                    break
                else:
                    i += 1
            out.append(text[start:i])
        else:
            out.append(text[i])
            i += 1
    if depth:
        raise ValueError("unclosed Lean comment")
    return "".join(out)


def sources(args):
    buckets = defaultdict(dict)
    for folder in args.directories:
        for path in folder.rglob("*.lean"):
            raw = path.read_bytes()
            digest = sha256(raw).hexdigest()
            parts = path.relative_to(folder).with_suffix("").parts
            for start in range(len(parts)):
                suffix = parts[start:]
                if all(re.fullmatch(r"[\w']+", piece) for piece in suffix):
                    buckets[".".join(suffix)][digest] = path
    seen, missing, external, entries = set(), set(), set(), {}
    stack = ["NineTenComplete"]
    while stack:
        name = stack.pop()
        if name in seen:
            continue
        seen.add(name)
        if name.split(".")[0] in ("Init", "Std", "Mathlib", "Batteries", "Aesop", "Qq", "Lean"):
            external.add(name)
            continue
        if name not in buckets:
            missing.add(name)
            continue
        versions = buckets[name]
        if len(versions) != 1:
            raise ValueError("disagreeing source versions for " + name)
        digest, path = next(iter(versions.items()))
        raw = path.read_bytes()
        children = set()
        for line in uncomment(raw.decode("utf-8-sig")).splitlines():
            found = re.fullmatch(r"\s*(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?(.+?)\s*", line)
            if found:
                modules = found.group(1).split()
                if any(not re.fullmatch(r"[\w'.]+", child) for child in modules):
                    raise ValueError("unsupported import syntax: " + line)
                children.update(modules)
        stack.extend(sorted(children))
        entries[name] = {"sha256": digest, "bytes": len(raw), "imports": sorted(children)}
    report({"root": "NineTenComplete", "module_count": len(entries),
            "raw_source_bytes": sum(r["bytes"] for r in entries.values()), "external": sorted(external),
            "unresolved_source_imports": sorted(missing), "sources": entries,
            "interpretation": "Source inventory and byte count only. Upstream acceptance requires its own checker."})
    return int(bool(missing))


def targets(args):
    ref = git(args.repo, "rev-parse", args.ref + "^{commit}")
    paths = git(args.repo, "ls-tree", "-r", "--name-only", ref, "reductions", "proofs").splitlines()
    proofs = {Path(p).stem for p in paths if p.startswith("proofs/erdos-132.") and p.endswith(".lean")}
    children = {}
    for path in sorted(p for p in paths if re.fullmatch(r"reductions/erdos-132(?:\.R\d+\.H\d+)*\.R\d+\.lean", p)):
        text = git(args.repo, "show", ref + ":" + path)
        body = uncomment(text)
        clauses = list(re.finditer(r"^def (H[1-9]\d*)\s*:\s*Prop\s*:=\s*", body, re.M))
        if not clauses:
            raise ValueError("unparsed normalized reduction: " + path)
        for i, match in enumerate(clauses):
            end = clauses[i+1].start() if i+1 < len(clauses) else len(body)
            clause = re.split(r"^(?:(?:private|noncomputable|protected)\s+)*(?:theorem|lemma|def|end)\b",
                              body[match.end():end], maxsplit=1, flags=re.M)[0].strip()
            child = Path(path).stem + "." + match.group(1)
            children[child] = {"reduction": path, "target": clause, "direct_proof_in_tree": child in proofs}
    report({"upstream_commit": ref, "reductions_checked": len({x["reduction"] for x in children.values()}),
            "children": children, "live_reservations_and_pull_requests_checked": False})


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest="mode", required=True)
    native = sub.add_parser("replay")
    for name in ("worker", "formal", "output"):
        native.add_argument(name, type=Path)
    ins = sub.add_parser("sources")
    ins.add_argument("directories", type=Path, nargs="+")
    tree = sub.add_parser("targets")
    tree.add_argument("repo", type=Path)
    tree.add_argument("--ref", default="HEAD")
    args = parser.parse_args()
    return {"replay": replay, "sources": sources, "targets": targets}[args.mode](args)


if __name__ == "__main__":
    raise SystemExit(main())
