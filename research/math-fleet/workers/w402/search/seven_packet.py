"""Assemble the two mathematical reductions for a direct five-case distance classification."""
import argparse
import hashlib
import json
from pathlib import Path
import re

from natural_seven import naturalize
from numerical_core import declarations
from rankless_direct import helper_source, numerical_source


def namespace(step):
    return "OMA.R_" + step.replace(".", "_")


def condition(lower, exact):
    return f"G.dist a b = {lower}" if exact else f"{lower} ≤ G.dist a b"


def graph_hypothesis(index, distance, exact):
    label = f"exactly {distance}" if exact else f"at least {distance}"
    return "\n".join([
        f"/-- The two exceptional vertices have graph distance {label}. -/",
        f"def H{index} : Prop :=",
        "  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (a b : V),",
        f"    G.Connected → {condition(distance, exact)} → Fintype.card V ≤ 21 →",
        "    (∀ v, 2 ≤ G.degree v) → (∀ v, v ≠ a → v ≠ b → 3 ≤ G.degree v) →",
        "    G.degree a ≤ 2 → G.degree b ≤ 2 →",
        "    (∀ c, G.Adj a c ∨ G.Adj b c → G.degree c = 3) →",
        "    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G", "",
    ])


def replace_partition(root_source):
    begin = root_source.index("/-- Connected graphs in which the exceptional vertices")
    h4 = root_source.index("def H4 : Prop :=", begin)
    last = "    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G\n"
    after = root_source.index(last, h4) + len(last)
    definitions = "\n".join(graph_hypothesis(i, d, d < 5) for i, d in enumerate((2,3,4,5), 1))
    text = root_source[:begin] + definitions + root_source[after:]
    start = text.index("  by_cases close : H.dist a b ≤ 3")
    end = text.index("\n\nend ", start)
    before = text[:start].replace("intro short middle far long V", "intro two three four remaining V")
    roles = [(2, "two"), (3, "three"), (4, "four")]
    alternatives = []
    for distance, case in roles:
        alternatives += [f"  by_cases h{distance} : H.dist a b = {distance}",
                         f"  · exact {case} X H a b conn h{distance} hi minimum rest atA.le atB.le near"]
    alternatives.append("  exact remaining X H a b conn (by omega) hi minimum rest atA.le atB.le near")
    return before + "\n".join(alternatives) + text[end:]


def last_partition(root):
    step = root + ".H4.R1"
    return "\n".join([
        "import OMAReductions.R_" + root.replace(".", "_"), "", "namespace " + namespace(step), "",
        "open SimpleGraph", "", graph_hypothesis(1,5,True), graph_hypothesis(2,6,False),
        f"theorem main : H1 → H2 → {namespace(root)}.H4 := by",
        "  intro five farther V _ G _ a b conn lower cap floor ordinary atA atB near",
        "  by_cases h : G.dist a b = 5",
        "  · exact five V G a b conn h cap floor ordinary atA atB near",
        "  exact farther V G a b conn (by omega) cap floor ordinary atA atB near", "",
        "end " + namespace(step), "",
    ])


def public_declarations(source):
    result = {}
    for header, body in declarations(source):
        match = re.match(r"^(?:def|abbrev|theorem|structure|inductive)\s+([A-Za-z_][A-Za-z_0-9'.]*)", header)
        if match:
            result[match[1]] = body
    return result


def combine_far(worker, root, old_source):
    parent = root + ".H4.R1"
    complete = old_source.index("theorem OMA.solution :")
    if "long_mark_distance G conn far cap floor ordinary" not in old_source[complete:]:
        raise ValueError("changed long-distance endpoint")
    small = helper_source(worker / "lean")
    imports = set()
    for text in (old_source, small):
        imports.update(re.findall(r"^import (Mathlib\.\S+)$", text, re.M))
    old = {}
    sections = re.findall(r"^namespace Erdos64BoundedCycles\n([\s\S]*?)^end Erdos64BoundedCycles\s*$", old_source, re.M)
    for section in sections:
        for name, body in public_declarations(section).items():
            if name in old:
                raise ValueError("duplicate qualified declaration: " + name)
            old[name] = body
    extra = []
    for name, body in public_declarations(small).items():
        if name not in old:
            extra.append(body)
        elif body != old[name]:
            raise ValueError("common declaration differs: " + name)
    previous = re.sub(r"^import \S+\n", "", old_source[:complete], flags=re.M).strip()
    out = ["import OMAReductions.R_" + parent.replace(".", "_"),
           *["import " + name for name in sorted(imports)], "", previous, "",
           "namespace Erdos64BoundedCycles", "", "open SimpleGraph", "",
           "\n\n".join(extra), "", "end Erdos64BoundedCycles", ""]
    for d in (6, 7, 8, 9):
        text, _, _ = numerical_source(worker, d)
        out.extend([text, ""])
    out.extend(["theorem OMA.solution : " + namespace(parent) + ".H2 := by",
                "  intro V _ G _ a b conn lower cap floor ordinary atA atB near",
                "  by_cases far : 10 ≤ G.dist a b",
                "  · exact Erdos64BoundedCycles.long_mark_distance G conn far cap floor ordinary",
                "  have alternatives : G.dist a b = 6 ∨ G.dist a b = 7 ∨ G.dist a b = 8 ∨ G.dist a b = 9 := by omega",
                "  rcases alternatives with h | h | h | h"])
    out.extend(f"  · exact Erdos64BoundedCycles.LocalDistance{d}.complete G conn h cap floor ordinary atA atB near"
               for d in (6, 7, 8, 9))
    return "\n".join([*out, ""])


def reproduce(worker, output):
    seven = json.loads((worker / "checker/seven-packet.json").read_bytes())
    previous = json.loads((worker / "checker/direct-packet.json").read_bytes())
    old_cases = {item["role"]: item for item in previous["cases"]}
    root = seven["original_step"] + ".R1"
    parent = root + ".H4.R1"

    def read_old(role):
        item = old_cases[role]
        data = (worker / item["source"]).read_bytes()
        if hashlib.sha256(data).hexdigest() != item["sha256"]:
            raise ValueError("modified predecessor source: " + item["path"])
        return data.decode()

    parts = {"original problem": replace_partition(read_old("original problem")),
             "distance five or greater": last_partition(root),
             "distance six or greater": combine_far(worker, root, read_old("distance at least ten"))}
    for d in range(2, 6):
        case = root if d < 5 else parent
        n = d - 1 if d < 5 else 1
        text = read_old(f"direct distance {d}")
        text, imports = re.subn(r"^import OMAReductions\.\S+$", "import OMAReductions.R_" + case.replace(".", "_"),
                                text, count=1, flags=re.M)
        text, end = re.subn(r"^theorem OMA\.solution : OMA\.[^\n]+ := by$",
                            f"theorem OMA.solution : {namespace(case)}.H{n} := by", text, count=1, flags=re.M)
        if (imports, end) != (1, 1):
            raise ValueError("the original direct leaf changed")
        parts[f"distance {d}"] = naturalize(worker, text, [d])
    parts["distance six or greater"] = naturalize(worker, parts["distance six or greater"], range(6, 10))
    for item in seven["cases"]:
        raw = parts[item["role"]].encode()
        if len(raw) != item["bytes"] or hashlib.sha256(raw).hexdigest() != item["sha256"]:
            raise ValueError(f"rebuild disagrees with the exact candidate {item['path']}")
        dest = output / item["path"]
        dest.parent.mkdir(parents=True, exist_ok=True)
        dest.write_bytes(raw)
    print("Reproduced all seven exact Lean source files.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("worker", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    reproduce(args.worker.resolve(), args.output.resolve())
