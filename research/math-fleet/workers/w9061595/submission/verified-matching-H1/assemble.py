"""Flatten the checked color lemmas and certificates into the canonical child proof."""
from pathlib import Path
import argparse
import re

def assemble(source, output):
    stem = "MatchingChildH1Adapter"
    parent = "OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H2_R1"
    ordered = []
    done = set()
    visiting = set()
    imported = set()

    def traverse(name):
        if name in done:
            return
        if name in visiting:
            raise ValueError(f"Cyclic imports at {name}")
        visiting.add(name)
        body = (source / (name + ".lean")).read_text()
        for match in re.finditer(r"^import (.+)$", body, re.M):
            for dependency in match.group(1).split("--")[0].split():
                if (source / (dependency + ".lean")).exists():
                    traverse(dependency)
                else:
                    imported.add(dependency)
        visiting.remove(name)
        done.add(name)
        ordered.append((name, body))

    traverse(stem)
    if parent not in imported:
        raise ValueError(f"Missing registered parent {parent}")
    lines = ["import " + parent]
    lines.extend("import " + name for name in sorted(imported) if name.startswith("Mathlib"))
    lines += ["", "/-!", "# Eleven-colorings of sparse or intersecting triple systems",
              "", "Color uncovered pairs by the sum of their vertex labels modulo eleven.",
              "The finite certificates below cover all packing orbits through six triples",
              "and all pairwise-intersecting orbits. Each valid extension is transported",
              "along an explicitly verified permutation of the eleven vertices.", "-/", ""]
    declaration = re.compile(r"^(?:(?:private|noncomputable|protected) )*(?:def|theorem|lemma|abbrev|structure|instance|inductive)\b")
    for name, body in ordered:
        lines.extend(["", "/- " + name + " -/", "section"])
        options = {}
        for line in body.splitlines():
            if line.startswith(("import ", "#print ", "#check ", "#eval ")):
                continue
            option = re.fullmatch(r"set_option (\w+) (\d+)", line)
            if option:
                options[option[1]] = option[2]
                continue
            if declaration.match(line):
                before = len(lines)
                if options and lines and lines[-1].rstrip().endswith("-/"):
                    first = before - 1
                    while first >= 0 and "/-" not in lines[first]:
                        first -= 1
                    if first >= 0 and lines[first].lstrip().startswith("/--"):
                        before = first
                lines[before:before] = [f"set_option {key} {val} in"
                                        for key, val in options.items()]
            lines.append(line)
        lines.append("end")
    output.write_text("\n".join(lines) + "\n")
    print(f"{len(ordered)} contributing modules, {output.stat().st_size} source bytes")

if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("sources", type=Path)
    p.add_argument("output", type=Path)
    args = p.parse_args()
    assemble(args.sources, args.output)
