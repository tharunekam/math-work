"""Assemble the two exact unconditional W843 statements in ordinary Lean.

The source is the original 50-object kernel archive. Its canonical reductions
stay imports. Source files become scoped blocks, and the two local asymptotic
infixes become calls to the same definitions. No proof search results are
assumed or supplied by this assembler.
"""
import argparse
import hashlib
import json
from pathlib import Path
import re
import zipfile

SOURCE_HASH = "0e9265de9bd3d4e91ae9e00b7a43b789e40bf489f590f064047bb701025b6633"
PARENT = "Erdos687.erdos_687.parts.iii.R3.H1.R1"
TARGETS = {"gap": PARENT + ".H1", "mass": PARENT + ".H1.R1.H1"}
NAMES = {"gap": "registered_gap", "mass": "registered_mass"}
IMPORT = re.compile(r"^(?:(?:public|meta) )*import (\S+)\s*$")


def code_lines(source):
    """Preserve column offsets while hiding nested comments and line comments."""
    depth = 0
    for line in source.splitlines():
        output = []
        i = 0
        while i < len(line):
            pair = line[i:i+2]
            if pair == "/-":
                depth += 1
                output.extend("  ")
                i += 2
            elif depth and pair == "-/":
                depth -= 1
                output.extend("  ")
                i += 2
            elif not depth and pair == "--":
                output.append(" " * (len(line)-i))
                break
            else:
                output.append(" " if depth else line[i])
                i += 1
        yield line, "".join(output)
    if depth:
        raise ValueError("Unterminated source comment")


def expand_relation(line):
    separator = ":,;∧∨↔→"
    opens, closes = "([{⟨", ")]}⟩"
    for symbol, predicate in ((" =o ", "Expdb.IsEqUpToInfinitesimal"),
                              (" ≤o ", "Expdb.IsLEUpToInfinitesimal")):
        while symbol in line:
            i = line.index(symbol)
            j = i + len(symbol)
            lo, hi = i-1, j
            depth = 0
            while lo >= 0:
                ch = line[lo]
                if ch in closes:
                    depth += 1
                elif ch in opens:
                    if depth == 0:
                        break
                    depth -= 1
                elif not depth and ch in separator:
                    break
                lo -= 1
            depth = 0
            while hi < len(line):
                ch = line[hi]
                if ch in opens:
                    depth += 1
                elif ch in closes:
                    if depth == 0:
                        break
                    depth -= 1
                elif not depth and ch in separator:
                    break
                hi += 1
            left, right = line[lo+1:i], line[j:hi]
            a, b = left.strip(), right.strip()
            if not a or not b:
                raise ValueError("Unmatched asymptotic relation: " + line)
            replacement = (left[:len(left)-len(left.lstrip())] + predicate + " (" + a + ") (" + b + ")"
                           + right[len(right.rstrip()):])
            line = line[:lo+1] + replacement + line[hi:]
    return line


def body(source, module, kind):
    if module == "ClassicalGap" and kind == "gap":
        start = source.index("theorem registered_mass :")
        finish = source.index("end Fleet687.ClassicalGap", start)
        source = source[:start] + source[finish:]
    if module == "Expdb.Basic.Asymptotics":
        # The explanatory text remains an ordinary comment after its notation command is expanded.
        source = source.replace("/-- `X =o Y` denotes", "/- `X =o Y` denotes")
        source = source.replace("/-- `X ≤o Y` denotes", "/- `X ≤o Y` denotes")
    if module == "Expdb.Fourier.L2Integral":
        before = "  unfold expSumSq\n  fun_prop"
        if source.count(before) != 1:
            raise ValueError("Unexpected proof of continuity in the source")
        source = source.replace(before, "  exact (expSum_continuous a ξ).norm.pow 2")
    scope = 0
    lines = ["section", "-- Source module " + module]
    for original, code in code_lines(source):
        command = code.strip()
        if (IMPORT.fullmatch(command) or command in ("module", "@[fun_prop]", "set_option warningAsError true in")
                or command.startswith("#print axioms ") or command.startswith("scoped[Expdb] infix:50 ")):
            continue
        if command == "@[expose] public section":
            original = code = "section"
        elif code.startswith("open scoped ") and "Expdb" in code.split()[2:]:
            remaining = [w for w in code.split()[2:] if w != "Expdb"]
            if not remaining:
                continue
            original = code = "open scoped " + " ".join(remaining)
        elif " =o " in code or " ≤o " in code:
            if original != code:
                raise ValueError("Asymptotic notation and a comment share a line")
            original = expand_relation(original)
        if re.match(r"^(?:(?:noncomputable )?section(?:\s|$)|namespace\s)", code):
            scope += 1
        elif re.match(r"^end(?:\s|$)", code):
            scope -= 1
            if scope < 0:
                raise ValueError("Unbalanced section in " + module)
        lines.append(original)
    lines.extend(["end"] * (scope+1))
    return "\n".join(lines) + "\n"


def assemble(sources, kind):
    target = TARGETS[kind]
    prerequisite = "OMAReductions.R_" + target.rsplit(".H1", 1)[0].replace(".", "_")
    modules = {n[:-5].replace("/", "."): data for n, data in sources.items()
               if n.endswith(".lean") and not n.startswith("OMAReductions/")}
    pieces, order = [], []
    def visit(module, path=()):
        if module in order:
            return
        if module in path:
            raise ValueError("Original source dependency cycle")
        src = modules[module]
        for _, command in code_lines(src):
            match = IMPORT.fullmatch(command.strip())
            if not match:
                continue
            dep = match[1]
            if dep.startswith("Mathlib") or dep.startswith("OMAReductions."):
                continue
            if module == "ClassicalGap" and dep == "IntegerWindow" and kind == "gap":
                continue
            if dep not in modules:
                raise ValueError("Unaccounted original import: " + dep)
            visit(dep, (*path, module))
        pieces.append(body(src, module, kind))
        order.append(module)
    visit("ClassicalGap")
    header = ("import " + prerequisite + "\nimport Mathlib\n\n"
              "-- Credits: @carterleffen (canonical prime-gap argument), teorth/expdb, and\n"
              "-- @tharunekam (W843 unconditional five-eighths gap and Chebyshev mass).\n\n")
    statement = prerequisite.removeprefix("OMAReductions.")
    conclusion = ("\ntheorem OMA.solution : OMA." + statement + ".H1 :=\n"
                  "  Fleet687.ClassicalGap." + NAMES[kind] + "\n")
    return (header + "\n".join(pieces) + conclusion).encode(), order


def generate(archive, output):
    if hashlib.sha256(archive.read_bytes()).hexdigest() != SOURCE_HASH:
        raise ValueError("W843 source archive does not match its original kernel receipt")
    with zipfile.ZipFile(archive) as z:
        sources = {n: z.read(n).decode() for n in z.namelist()}
    output.mkdir(parents=True, exist_ok=True)
    receipt = {}
    for kind, target in TARGETS.items():
        data, order = assemble(sources, kind)
        filename = target + ".lean"
        (output / filename).write_bytes(data)
        receipt[kind] = {"filename": filename, "source_bytes": len(data),
                         "sha256": hashlib.sha256(data).hexdigest(), "ordered_modules": order}
    return receipt


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archive", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    print(json.dumps(generate(args.archive, args.output), indent=2))
