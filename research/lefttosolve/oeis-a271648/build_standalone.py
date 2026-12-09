"""Flatten the research proof into a single Mathlib-only Lean source.

Statement.lean, including its import and final newline, starts the result
verbatim. Other modules follow in dependency order. Source-level Elab.async
settings are omitted because the official checker restricts allowed options.
"""
import argparse
from hashlib import sha256
from pathlib import Path
import re

SOURCE_SHA256 = "a041d8df2a1c743f25b87183e55dc201aae2c5194a44835adcc1788046d26ae9"
LIMIT_BYTES = 524288
FOLDER = Path(__file__).resolve().parent / "lean"
OUTPUT = FOLDER / "A271648Standalone.lean"
IMPORT = re.compile(r"^import ([A-Za-z][A-Za-z0-9_]*)$")
NS = re.compile(r"^namespace ([A-Za-z][A-Za-z0-9_.]*)$")
END = re.compile(r"^end ([A-Za-z][A-Za-z0-9_.]*)$")
DECL = re.compile(
    r"^(?:@\[[^\]]*\]\s+)*(?:(?:private|protected|noncomputable|opaque)\s+)*"
    r"(?:def|theorem|lemma|abbrev|structure|inductive|class)\s+(\w+)"
)


def source_modules():
    modules = {}
    visiting = set()

    def visit(name):
        if name in modules or name == "Mathlib":
            return
        if name in visiting:
            raise ValueError(f"Import cycle through {name}")
        visiting.add(name)
        raw = (FOLDER / f"{name}.lean").read_bytes()
        lines = raw.decode().splitlines(keepends=True)
        for line in lines:
            if line.startswith("import "):
                match = IMPORT.fullmatch(line.rstrip("\r\n"))
                if not match:
                    raise ValueError(f"Unexpected import syntax in {name}: {line.strip()}")
                visit(match[1])
        modules[name] = raw
        visiting.remove(name)

    visit("Statement")
    visit("Main")
    return modules


def inspect_names(name, body, seen):
    scopes = []
    for line in body.splitlines():
        if m := NS.fullmatch(line):
            scopes.append(m[1])
        elif m := END.fullmatch(line):
            if not scopes or scopes.pop() != m[1]:
                raise ValueError(f"Unbalanced namespace in {name}: {line}")
        elif m := DECL.match(line):
            qualified = ".".join(scopes + [m[1]])
            if qualified in seen:
                raise ValueError(f"Duplicate declaration {qualified} in {seen[qualified]} and {name}")
            seen[qualified] = name
    if scopes:
        raise ValueError(f"Namespace left open by {name}: {scopes}")


def build():
    modules = source_modules()
    statement = modules["Statement"]
    if sha256(statement).hexdigest() != SOURCE_SHA256:
        raise ValueError("The frozen permutation-count statement changed")
    parts = [statement.decode().rstrip("\n") + "\n"]
    seen = {}
    removed_settings = 0
    for name, raw in modules.items():
        original = raw.decode()
        inspect_names(name, original, seen)
        if name == "Statement":
            continue
        lines = []
        for line in original.splitlines():
            if IMPORT.fullmatch(line):
                continue
            if line == "set_option Elab.async false":
                removed_settings += 1
                continue
            if line.startswith("set_option ") and not re.fullmatch(r"set_option (maxRecDepth|maxHeartbeats) [0-9]+(?: in)?", line):
                raise ValueError(f"Unreviewed standalone option in {name}: {line}")
            lines.append(line)
        parts.append(f"\n/- Source module {name}. -/\n\n" + "\n".join(lines).strip("\n") + "\n")
    if "OeisA271648.main" not in seen or "main" in seen:
        raise ValueError("The modular source theorem or standalone root name changed")
    parts.append("\n/-- Shar's original permutation-count conjecture. -/\n"
                 "theorem main : OeisA271648.SourceConjecture := OeisA271648.main\n")
    result = "".join(parts).encode()
    if not result.startswith(statement):
        raise ValueError("Frozen statement is not a byte-for-byte prefix")
    imports = [s for s in result.decode().splitlines() if s.startswith("import ")]
    if imports != ["import Mathlib"] or len(result) > LIMIT_BYTES:
        raise ValueError(f"Unexpected standalone imports or source size: {imports}, {len(result)}")
    return result, len(modules), len(seen)+1, removed_settings


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check",action="store_true",help="Check that the existing output is current")
    args=parser.parse_args()
    result,modules,names,settings=build()
    if args.check:
        if not OUTPUT.is_file() or OUTPUT.read_bytes()!=result:
            raise SystemExit("Standalone Lean source needs regeneration")
    else:
        OUTPUT.write_bytes(result)
    print(f"{OUTPUT.name}: {len(result)} bytes; {modules} modules; {names} explicitly named declarations; "
          f"{settings} async settings removed; SHA256 {sha256(result).hexdigest()}")


if __name__ == "__main__":
    main()
