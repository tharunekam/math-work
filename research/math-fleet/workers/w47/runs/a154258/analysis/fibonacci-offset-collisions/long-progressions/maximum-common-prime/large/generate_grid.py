"""Emit finite Lean kernel proof terms for all ordered pairs of field labels, in both parities."""
import argparse
from math import isqrt
from pathlib import Path


def dictionary(phase):
    unit = 1 << 308
    den = 2 * unit
    numer = unit + isqrt(5 * unit**2)
    powers = [(1, 0)]
    for _ in range(38):
        a, b = powers[0]
        powers.insert(0, (b - a, a))
    for _ in range(260):
        a, b = powers[-1]
        powers.append((b, a + b))
    pool = [(0, 0)] + powers
    assert len(pool) == 300
    result = set()
    for a, b in pool:
        for j, (c, d) in enumerate(pool):
            if j and (j - 39 + phase) % 2:
                continue
            u, v = 2*b-a+c, 2*a+b+d
            x = 10000*(den*u+numer*v)//den
            assert x >= 0 and abs(v)*10000 < den
            result.add(x)
    return sorted(result)


def generate(root, phase):
    prefix = f"SevenGridP{phase}"
    ns = f"A154258.SevenGrid.P{phase}"
    defs = []
    def emit_tree(values):
        if not values:
            return ".nil"
        middle = len(values)//2
        left = emit_tree(values[:middle])
        right = emit_tree(values[middle+1:])
        expr = f"(.node {left} {values[middle]} {right})"
        if len(values) < 100:
            return expr
        name = f"branch{len(defs)}"
        defs.append(f"private noncomputable def {name} : SearchTree := {expr}")
        return name
    values = dictionary(phase)
    assert len(values) == [39633,39500][phase]
    top = emit_tree(values)
    header = f"\nset_option maxHeartbeats 0\nset_option maxRecDepth 200000\nnamespace {ns}\n"
    end = f"\nend {ns}\n"
    name = prefix+"Data"
    (root/(name+".lean")).write_text("import SevenGrid\n"+header+"\n".join(defs)+f"\nnoncomputable def tree : SearchTree := {top}\n"+end,encoding="utf-8")
    blocks = 30
    names = []
    for k in range(blocks):
        tag = f"block{k:02d}"
        name = f"{prefix}B{k:02d}"
        names.append(name)
        proof = (f"theorem {tag} : ∀ u : Fin 10, ∀ j : Fin 300, "
                 f"labelOK tree {phase} ({10*k}+u.val) j.val = true := by decide +kernel\n"
                 f"#print axioms {tag}\n")
        (root/(name+".lean")).write_text(f"import {prefix}Data\n"+header+proof+end,encoding="utf-8")
    out = ["import "+n for n in names]+[header]
    out += [f"private theorem labels (k : Fin 30) (u : Fin 10) (j : Fin 300) :",
            f"    labelOK tree {phase} (10*k.val+u.val) j.val = true := by","  fin_cases k"]
    out += [f"  · exact block{k:02d} u j" for k in range(blocks)]
    out += [f"theorem center_valid {{x : ℕ}} (h : GridPoint {phase} x) :",
            "    present tree x = true ∧ startOK tree x = true := by",
            "  obtain ⟨i,j,allowedAt,rfl⟩ := h",
            "  have hi := i.isLt",
            "  have z := labels ⟨i.val/10,by omega⟩ ⟨i.val%10,by omega⟩ j",
            f"  change labelOK tree {phase} (10*(i.val/10)+i.val%10) j.val = true at z",
            "  rw [show 10*(i.val/10)+i.val%10=i.val by omega] at z",
            "  simpa only [labelOK,allowedAt,Bool.not_true,Bool.false_or,Bool.and_eq_true] using z",
            f"theorem phase_excluded {{y z u v w : ℕ}}",
            f"    (ay : GridPoint {phase} y) (az : GridPoint {phase} z) (au : GridPoint {phase} u)",
            f"    (av : GridPoint {phase} v) (aw : GridPoint {phase} w)",
            "    (lo : y+299992≤z) (hi : z≤y+486008)",
            "    (a : Within y z 1 u) (b : Within y z 2 v) (c : Within y z 3 w) : False :=",
            "  excluded (center_valid ay).2 (center_valid az).1 lo hi",
            "    (center_valid au).1 (center_valid av).1 (center_valid aw).1 a b c",
            "#print axioms center_valid","#print axioms phase_excluded",end]
    (root/(prefix+"Complete.lean")).write_text("\n".join(out),encoding="utf-8")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("directory",type=Path)
    parser.add_argument("phase",type=int,choices=[0,1])
    args = parser.parse_args()
    args.directory.mkdir(exist_ok=True,parents=True)
    generate(args.directory,args.phase)
