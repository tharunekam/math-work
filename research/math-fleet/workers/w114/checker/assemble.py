"""Assemble the W114 theorem from its local Lean dependency closure."""
import argparse
import hashlib
import json
from pathlib import Path
import re


RUN = Path(__file__).resolve().parent.parent / "runs/20261205-erdos1052-43-certificate"
LOCAL = "MathFleet.W114."
REQUIRED = "OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3_H4_R1_H1_R1_H1_R1_H2_R1"
NAME = re.compile(r"[A-Za-z][A-Za-z0-9_]*")
HEADER = re.compile(r"^import ([A-Za-z][A-Za-z0-9_.]*)$", re.MULTILINE)


def assemble(directory, entry):
    imports = []
    modules = {}
    visiting = set()

    def visit(name):
        if not NAME.fullmatch(name):
            raise ValueError(f"unsupported worker module name: {name}")
        if name in modules:
            return
        if name in visiting:
            raise ValueError(f"cyclic worker import at {name}")
        visiting.add(name)
        source = (directory / (name + ".lean")).read_text()
        matches = list(HEADER.finditer(source))
        if not matches or source[:matches[0].start()].strip():
            raise ValueError(f"module {name} must start with an explicit import")
        end = 0
        for match in matches:
            if source[end:match.start()].strip():
                raise ValueError(f"misplaced import in {name}")
            dependency = match.group(1)
            if dependency.startswith(LOCAL):
                visit(dependency.removeprefix(LOCAL))
            elif dependency == REQUIRED or dependency == "Mathlib" or dependency.startswith("Mathlib."):
                if dependency not in imports:
                    imports.append(dependency)
            else:
                raise ValueError(f"unexpected import {dependency} in {name}")
            end = match.end()
        modules[name] = source[end:].strip("\n") + "\n"
        visiting.remove(name)

    visit(entry)
    if REQUIRED not in imports:
        raise ValueError("the exact canonical parent reduction is absent")
    ordered = [REQUIRED, *(imp for imp in imports if imp != REQUIRED)]
    header = "".join(f"import {name}\n" for name in ordered)
    return header + "\n" + "\n".join(modules.values()), list(modules)


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("entry", help="worker development module, without directory or Lean suffix")
    cli.add_argument("output", type=Path)
    cli.add_argument("--directory", type=Path, default=RUN / "development")
    cli.add_argument("--submission", action="store_true", help="also require the exact exported theorem signature")
    args = cli.parse_args()
    source, order = assemble(args.directory, args.entry)
    if args.submission:
        signature = re.compile(r"(?m)^theorem solution\s*:\s*(?:_root_\.)?OMA\." +
                               re.escape(REQUIRED.removeprefix("OMAReductions.")) + r"\.H2\s*:=")
        if len(signature.findall(source)) != 1:
            raise ValueError("expected exactly one declaration with the canonical solution type")
    data = source.encode()
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_bytes(data)
    sha = hashlib.sha256(data).hexdigest()
    blob = hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()
    print(json.dumps(dict(modules=order, bytes=len(data), sha256=sha, git_blob=blob)))


if __name__ == "__main__":
    main()
