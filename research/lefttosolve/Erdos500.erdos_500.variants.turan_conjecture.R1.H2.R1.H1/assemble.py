"""Assemble the W251 module graph into the official, single step-proof path."""

import argparse
import hashlib
import json
import re
from pathlib import Path

ROOT_MODULE = "W251Canonical"
STEP = "Erdos500.erdos_500.variants.turan_conjecture.R1.H2.R1.H1"
PARENT = "R_Erdos500_erdos_500_variants_turan_conjecture_R1_H2_R1"
HYPOTHESIS = f"OMA.{PARENT}.H1"
PARENT_DEPENDENCY = "FormalConjecturesForMathlib.Combinatorics.Hypergraph.Finite"
IMPORT = re.compile(r"import\s+([\w.]+)\s*")
SCOPE = re.compile(r"(?:noncomputable\s+)?(section|namespace)(?:\s+([\w.]+))?\s*")
END = re.compile(r"end(?:\s+([\w.]+))?\s*")


def code_lines(lines):
    """Only inspect commands outside nested Lean comments."""
    depth = 0
    for line in lines:
        result = []
        i = 0
        while i < len(line):
            if line.startswith("/-", i):
                depth += 1
                i += 2
            elif depth and line.startswith("-/", i):
                depth -= 1
                i += 2
            elif not depth and line.startswith("--", i):
                break
            else:
                if not depth:
                    result.append(line[i])
                i += 1
        yield "".join(result).rstrip()
    if depth:
        raise ValueError("unterminated Lean comment")


def assemble(source, destination):
    modules = {}
    visiting = set()
    external = set()

    def load(name):
        if name in modules:
            return
        if name in visiting:
            raise ValueError(f"cyclic imports through {name}")
        visiting.add(name)
        path = source / f"{name}.lean"
        original = path.read_bytes()
        lines = original.decode("utf-8").splitlines(keepends=True)
        bodies = []
        scopes = []
        for line, code in zip(lines, list(code_lines(lines)), strict=True):
            imported = IMPORT.fullmatch(code)
            if imported:
                dep = imported[1]
                if dep.startswith("W251"):
                    load(dep)
                elif dep == "Mathlib" or dep.startswith("Mathlib."):
                    external.add(dep)
                elif dep != PARENT_DEPENDENCY:
                    raise ValueError(f"unhandled external dependency {dep} in {name}")
                continue
            if code.startswith("set_option ") and not code.endswith(" in"):
                raise ValueError(f"{name} has an option without declaration-local scope: {code}")
            entry = SCOPE.fullmatch(code)
            end = END.fullmatch(code)
            if entry:
                scopes.append((entry[1], entry[2]))
            elif end:
                if not scopes:
                    raise ValueError(f"unexpected {code} in {name}")
                _, label = scopes.pop()
                if end[1] and end[1] != label:
                    raise ValueError(f"mismatched {code} in {name}")
            bodies.append(line)
        if any(kind == "namespace" or label for kind, label in scopes):
            raise ValueError(f"unexpected unclosed scope in {name}: {scopes}")
        body = "".join(bodies).strip()
        body += "\n\nend" * len(scopes)
        modules[name] = (hashlib.sha256(original).hexdigest(), body)
        visiting.remove(name)

    load(ROOT_MODULE)
    if "W251SixClassify" in modules:
        raise ValueError("the obsolete million-mask classifier is a dependency")
    imports = [f"import OMAReductions.{PARENT}", *[f"import {m}" for m in sorted(external)]]
    parts = ["\n".join(imports), "/-! # Razborov’s induced-restricted tetrahedron bound -/"]
    for name, (_, body) in modules.items():
        body = re.sub(r"^/\-!", "/-", body, flags=re.MULTILINE)
        parts.append(f"section\n\n{body}\n\nend")
    parts.append(f"theorem OMA.solution : {HYPOTHESIS} :=\n  W251Canonical.restricted_tetrahedron")
    candidate = ("\n\n".join(parts) + "\n").encode()
    if len(candidate) > 512 * 1024:
        raise ValueError("candidate exceeds the 512 KiB official step limit")
    target = destination / "proofs" / f"{STEP}.lean"
    target.parent.mkdir(parents=True, exist_ok=True)
    target.write_bytes(candidate)
    receipt = {
        "proof": target.relative_to(destination).as_posix(),
        "bytes": len(candidate),
        "sha256": hashlib.sha256(candidate).hexdigest(),
        "imports": imports,
        "modules": {name: sha for name, (sha, _) in modules.items()},
    }
    print(json.dumps(receipt, indent=2))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source", type=Path, default=Path(__file__).resolve().parent)
    parser.add_argument("--destination", type=Path, default=Path(__file__).resolve().parent / "candidate")
    options = parser.parse_args()
    assemble(options.source, options.destination)
