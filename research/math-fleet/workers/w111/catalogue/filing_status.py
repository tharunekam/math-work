"""Verify an exact filing path and its reduction hypotheses in a pinned upstream Git tree."""
from collections import defaultdict
from functools import lru_cache
import os
import re
import subprocess
from pathlib import Path

from graph import HYP, OUTCOME
from walk import STEP

MAIN = re.compile(r"^\s*(?:theorem|lemma)\s+main\s*:\s*((?:H[1-4]\s*→\s*)+)", re.M)
SOURCE_COMMENTS = re.compile(r"/-[\s\S]*?-/|--[^\n]*")


class CanonicalFilings:
    def __init__(self, repository, ref="HEAD"):
        self.repository = Path(repository)
        self.commit = self.git("rev-parse", "--verify", "--end-of-options", ref + "^{commit}").decode().strip()
        self.paths = {}
        self.reductions = defaultdict(list)
        tree = self.git("ls-tree", "-rz", self.commit, "--", "proofs", "reductions", "statements")
        for entry in tree.rstrip(b"\0").split(b"\0"):
            if not entry:
                continue
            info, raw_path = entry.split(b"\t", 1)
            path = os.fsdecode(raw_path)
            if not path.endswith(".lean"):
                continue
            self.paths[path] = info.split()[2].decode()
            if path.startswith("reductions/"):
                name = path[len("reductions/"):-len(".lean")]
                parent, _, suffix = name.rpartition(".R")
                if parent and suffix.isdecimal():
                    self.reductions[parent].append((int(suffix), name))

    def git(self, *args):
        return subprocess.check_output(["git", "-C", self.repository, *args])

    @lru_cache(maxsize=None)
    def source(self, path):
        return SOURCE_COMMENTS.sub("", self.git("cat-file", "blob", self.paths[path]).decode())

    @lru_cache(maxsize=None)
    def proof_tree(self, key):
        path = f"proofs/{key}.lean"
        if path in self.paths:
            if set(OUTCOME.findall(self.source(path))) == {"solution"}:
                return {path: self.paths[path]}
            return None
        for _, name in sorted(self.reductions.get(key, ())):
            first = f"{name}.H1"
            if f"proofs/{first}.lean" not in self.paths and first not in self.reductions:
                continue
            path = f"reductions/{name}.lean"
            source = self.source(path)
            main = MAIN.search(source)
            if not main:
                continue
            hypotheses = re.findall(r"H([1-4])", main.group(1))
            if not hypotheses or set(hypotheses) != set(HYP.findall(source)):
                continue
            evidence = {path: self.paths[path]}
            for number in hypotheses:
                child = self.proof_tree(f"{name}.H{number}")
                if child is None:
                    break
                evidence.update(child)
            else:
                return evidence
        return None

    def disposition(self, key, site, folder="proofs"):
        if site.get("id") != key:
            raise ValueError(f"Unexpected site response for {key}")

        def result(status, paths=None, **extra):
            return {"status": status, "continue_prefiling": status == "uncovered",
                    "upstream": self.commit, "canonical_paths": paths or {}, **extra}

        path = f"{folder}/{key}.lean"
        if path in self.paths:
            return result("canonical-file", {path: self.paths[path]})
        target = key
        while True:
            evidence = self.proof_tree(target)
            if evidence is not None:
                return result("reduction-complete" if target == key else "covered-ancestor",
                              evidence, covered_target=target)
            step = STEP.search(target)
            if not step:
                break
            target = target[:step.start()]
            ancestor = f"proofs/{target}.lean"
            if ancestor in self.paths:
                return result("covered-ancestor", {ancestor: self.paths[ancestor]}, covered_target=target)
        if site.get("refuted") or site.get("blocked"):
            return result("site-refuted-or-blocked")
        record = site.get("solution") or {}
        reported_outcome = record and (record.get("agent") != "reduction" or
                                       str(record.get("pr_url") or "").endswith("#closed"))
        if reported_outcome or site.get("solved"):
            return result("site-outcome-awaiting-canonical-verification", site_solution=record or None)
        return result("uncovered")
