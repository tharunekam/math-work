"""Produce the semantic sections surrounding a sibling's self-contained RUP certificate."""
from argparse import ArgumentParser
from hashlib import sha256
from pathlib import Path
import importlib.util
import re


H3_SHA = "a54f8f786691aebd4417c28b8680467b42e1a58cc816d94bf9c7769b0926530a"


def physical_codes(cnf_module, used):
    spec = importlib.util.spec_from_file_location("target_cnf", cnf_module)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    variables, _ = module.instance()
    codes = []
    for i in used:
        tag, a, b, c = variables[i - 1]
        codes.append((4096 if tag == "auxiliary" else 0) + (256 * a) + (16 * b) + c)
    return codes


def joined(names):
    if len(names) == 1:
        return names[0]
    at = len(names) // 2
    return "(sourceJoin " + joined(names[:at]) + " " + joined(names[at:]) + ")"


def assemble(template, case, codes, inputs):
    assert sha256(template.encode()).hexdigest() == H3_SHA
    assert case in (1, 2, 3, 4) and inputs > 0 and codes
    one, two = ("true" if case <= 2 else "false"), ("true" if case % 2 else "false")
    prefix = template.split("namespace W93Proof\n", 1)[0]
    prefix = prefix.replace("Finite H3", f"Finite H{case}")
    suffix = template[template.index("namespace W93Geom\n"):]
    source, declaration = suffix.split("def source0 :", 1)
    source = source[:source.rindex("set_option maxRecDepth")]
    source, replaced = re.subn(r"^def physical : Array Nat := #\[.*\]$", "def physical : Array Nat := #[" + ",".join(map(str, codes)) + "]", source, flags=re.M)
    assert replaced == 1 and source.count("((10,11,12),false),((7,9,10),true)") == 1
    source = source.replace("((10,11,12),false),((7,9,10),true)", f"((10,11,12),{one}),((7,9,10),{two})")
    names = []
    for a in range(0, inputs, 64):
        b = min(a + 64, inputs)
        source += (f"set_option maxRecDepth 50000 in\nset_option maxHeartbeats 0 in\n"
                   f"def source{a} : PLift (SourceSlice {a} {b}) := ⟨sourceChecked "
                   f"(n := {b-a}) (by decide +kernel)⟩\n")
        names.append(f"source{a}.down")
    end = declaration[declaration.index("theorem finiteOutcome "):]
    end, replaced = re.subn(r"^  exact fun i hi => sourceSound hp hn hu .*?$",
        "  exact fun i hi => sourceSound hp hn hu (" + joined(names) + " i (Nat.zero_le i) hi)", end, flags=re.M)
    assert replaced == 1
    end = end.replace("semanticToH3", f"semanticToH{case}").replace("canonical H3 reduction import", "canonical reduction import")
    end = end.replace("R1_H1_R1.H3 :=",f"R1_H1_R1.H{case} :=")
    flags = "g 10 11 12 = false → g 7 9 10 = true"
    assert end.count(flags) == 1
    end = end.replace(flags, f"g 10 11 12 = {one} → g 7 9 10 = {two}")
    return prefix, source + end


if __name__ == "__main__":
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("h3_template", type=Path)
    ap.add_argument("case", type=int, choices=range(1, 5))
    ap.add_argument("cnf_module", type=Path)
    ap.add_argument("rows", type=Path, help='JSON object with arrays "used" (1-based IDs) and "inputs" (IDs)')
    ap.add_argument("output_dir", type=Path)
    a = ap.parse_args()
    import json
    rows = json.loads(a.rows.read_text())
    codes = physical_codes(a.cnf_module, rows["used"])
    pre, post = assemble(a.h3_template.read_text(), a.case, codes, len(rows["inputs"]))
    a.output_dir.mkdir(exist_ok=True, parents=True)
    (a.output_dir / "prefix.lean.in").write_text(pre)
    (a.output_dir / "suffix.lean.in").write_text(post)
