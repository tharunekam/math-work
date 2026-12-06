#!/usr/bin/env python3
"""Assemble the Hodge R2.H2 submission from immutable local Git trees.

Usage: python3 -I assemble_hodge_r2h2.py WORKER_GIT WORKER_COMMIT UPSTREAM_GIT
       UPSTREAM_COMMIT OUTPUT [--stock-lint] [--receipt PATH]
For --stock-lint, use a clean checkout at UPSTREAM_COMMIT and set OUTPUT to
its proofs/wp-hodge-conjecture.R2.H2.lean. The script never creates a commit.
"""

import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys

ROOT = "W863OrdinarySupport"
BASE = "research/lefttosolve/wp-hodge-conjecture"
TARGET = "wp-hodge-conjecture.R2.H2"
PROOF = f"proofs/{TARGET}.lean"
R1 = "OMAReductions.R_wp_hodge_conjecture_R1"
R2 = "OMAReductions.R_wp_hodge_conjecture_R2"
STATEMENT = "OMAStatements.S_wp_hodge_conjecture"
IMPORT = re.compile(r"^import ([A-Za-z0-9_.]+)\n", re.M)
NOTATION = 'local notation "Δᵃ" => OMA.S_wp_hodge_conjecture.stdSimplex\n'
DONORS = {"NOTICE": "eacf0f8ee9d9e43893602b057ac7287b91703859",
          "LICENSE": "556b87574552f58e6f77259d325fcf4d621bfd38"}
R1_BLOB = "cb32d038145b3bdac3941eebfd41887b6c2a8c2d"
R1_LEMMAS = ("sum_mul_star_ne_zero", "projPt_eq_iff", "projAlg_empty", "projAlg_union")
ATTRIBUTION = """ /-
Registered target: the ordinary support step H2 in the Hodge reduction R2 by @matthewalbert-tech.
The four projector and algebraic-set lemmas from reduction R1 are due to @AnilAlapati.
Real quantifier elimination is adapted from Forall (Astrio), with Lean FRO benchmark
syntax and semantics. The donor NOTICE and Apache license follow the proof.
-/""".lstrip()
FINAL = "theorem OMA.solution : OMA.R_wp_hodge_conjecture_R2.H2 :=\n  W863OrdinarySupport.registered"


def git(repository, *args):
    return subprocess.check_output(["git", "-C", str(repository), *args])


def oid(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()


class Snapshot:
    def __init__(self, repo, revision):
        if not re.fullmatch(r"[0-9a-f]{40}", revision):
            raise ValueError("supply a full immutable Git commit for both inputs")
        self.repo = Path(repo).resolve()
        self.revision = revision
        if git(self.repo, "cat-file", "-t", revision).strip() != b"commit":
            raise ValueError(f"{revision} does not resolve to a commit")
        self.inputs = {}

    def read(self, path, expected=None):
        spec = f"{self.revision}:{path}"
        blob = git(self.repo, "rev-parse", "--verify", spec).decode("ascii").strip()
        if expected and blob != expected:
            raise ValueError(f"unexpected source revision for {path}: {blob}")
        raw = git(self.repo, "cat-file", "blob", blob)
        if oid(raw) != blob:
            raise ValueError(f"Git object verification failed for {path}")
        self.inputs[path] = {"blob": blob, "bytes": len(raw),
                             "sha256": hashlib.sha256(raw).hexdigest()}
        return raw.decode("utf-8")


def r1_support(upstream):
    path = "reductions/wp-hodge-conjecture.R1.lean"
    source = upstream.read(path, R1_BLOB)
    bodies = []
    for name in R1_LEMMAS:
        match = re.search(r"^lemma " + name + r" .*?(?=^lemma )", source, re.S | re.M)
        if match is None:
            raise ValueError(f"missing R1 lemma {name}")
        bodies.append(match.group().rstrip())
    return "\n\n".join(["namespace OMA.R_wp_hodge_conjecture_R1",
                        "open OMA.S_wp_hodge_conjecture\nopen scoped BigOperators",
                        *bodies, "end OMA.R_wp_hodge_conjecture_R1"])


def assemble(worker, upstream):
    if git(upstream.repo, "ls-tree", "--name-only", upstream.revision, "--", PROOF).strip():
        raise ValueError(f"{PROOF} already exists on the selected upstream revision")
    r2 = upstream.read("reductions/wp-hodge-conjecture.R2.lean")
    if not re.search(r"^def H2 : Prop :=", r2, re.M):
        raise ValueError("the registered parent has no H2 declaration")
    prior = r1_support(upstream)
    visiting, completed, imports = set(), {}, set()

    def visit(name):
        if name in completed:
            return
        if name in visiting:
            raise ValueError(f"cyclic worker import at {name}")
        visiting.add(name)
        source = worker.read(f"{BASE}/{name}.lean")
        for module in IMPORT.findall(source):
            if re.fullmatch(r"W863[A-Za-z0-9_]+", module):
                visit(module)
            elif re.fullmatch(r"Mathlib(?:\.[A-Za-z0-9_]+)*", module):
                imports.add(module)
            elif module not in {STATEMENT, R1, R2}:
                raise ValueError(f"unexpected import in {name}: {module}")
        source = IMPORT.sub("", source)
        if re.search(r"^\s*import\b", source, re.M):
            raise ValueError(f"unparsed import in {name}")
        if NOTATION in source:
            source = source.replace(NOTATION, "").replace("Δᵃ", "OMA.S_wp_hodge_conjecture.stdSimplex")
        # Module docstrings cannot all belong to one Lean module. Ordinary
        # comments retain their full original text and attribution.
        source = source.replace("/-!", "/-")
        completed[name] = f"-- {name}\n{source.strip()}"
        visiting.remove(name)

    visit(ROOT)
    headers = "\n".join(f"import {m}" for m in [R2, *sorted(imports)])
    parts = [headers, ATTRIBUTION, prior, *completed.values(), FINAL]
    for name, expected in DONORS.items():
        donor = worker.read(f"{BASE}/third-party/astrio-rcf/{name}", expected)
        if "/-" in donor or "-/" in donor:
            raise ValueError(f"invalid block-comment delimiter in {name}")
        parts.extend([f"-- Third-party {name}", f"/-\n{donor}-/"])
    proof = ("\n\n".join(parts) + "\n").encode("utf-8")
    # This ID is a reduction step. Stock applies the exception list to
    # catalogue-root proof files only, so the default applies even if the
    # step is mentioned in large_proofs.txt.
    stock_lint = upstream.read("tools/lint.py")
    limit = re.search(r"^cap_kib = ([0-9]+)$", stock_lint, re.M)
    if limit is None:
        raise ValueError("read the revised stock size rules before assembling")
    cap_kib = int(limit.group(1))
    if len(proof) > cap_kib * 1024:
        raise ValueError(f"{len(proof)} bytes exceed the stock {cap_kib} KiB limit")
    return proof, {"target": TARGET, "destination": PROOF,
                   "worker": worker.revision, "upstream": upstream.revision,
                   "worker_inputs": worker.inputs, "upstream_inputs": upstream.inputs,
                   "modules": list(completed), "mathlib_imports": sorted(imports),
                   "r1_lemmas": R1_LEMMAS, "cap_kib": cap_kib,
                   "bytes": len(proof), "git_blob": oid(proof),
                   "sha256": hashlib.sha256(proof).hexdigest()}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("worker_git")
    parser.add_argument("worker_commit")
    parser.add_argument("upstream_git")
    parser.add_argument("upstream_commit")
    parser.add_argument("output", type=Path)
    parser.add_argument("--receipt", type=Path)
    parser.add_argument("--stock-lint", action="store_true")
    args = parser.parse_args()
    worker = Snapshot(args.worker_git, args.worker_commit)
    upstream = Snapshot(args.upstream_git, args.upstream_commit)
    raw, receipt = assemble(worker, upstream)
    dest = args.output.resolve()
    if args.stock_lint:
        if dest != upstream.repo / PROOF or git(upstream.repo, "rev-parse", "HEAD").decode().strip() != upstream.revision:
            raise ValueError("--stock-lint needs the canonical proof path in the pinned upstream checkout")
        if git(upstream.repo, "status", "--porcelain", "--", "tools", "data", "reductions", "statements", "content/proposals"):
            raise ValueError("stock lint needs clean upstream control and catalog files")
    dest.parent.mkdir(parents=True, exist_ok=True)
    dest.write_bytes(raw)
    if args.stock_lint:
        run = subprocess.run([sys.executable, "-I", "tools/lint.py", PROOF, "data/catalog.json"],
                             cwd=upstream.repo, text=True, capture_output=True)
        receipt["stock_lint"] = json.loads(run.stdout)
        passed = run.returncode == 0 and receipt["stock_lint"].get("ok") is True
    else:
        passed = True
    report = json.dumps(receipt, indent=2, ensure_ascii=False) + "\n"
    if args.receipt is None:
        sys.stdout.write(report)
    else:
        args.receipt.write_text(report, encoding="utf-8")
    return 0 if passed else 1


if __name__ == "__main__":
    sys.exit(main())
