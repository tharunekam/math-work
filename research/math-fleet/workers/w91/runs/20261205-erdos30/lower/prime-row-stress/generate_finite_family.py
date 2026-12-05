#!/usr/bin/env python3
"""Generate Lean definitions and proofs for the 39 source rulers and their 194 crops."""
import json
from pathlib import Path


HERE = Path(__file__).resolve().parent
DATA = json.loads((HERE / "source-crops-194.json").read_text())
SOURCES = {row["id"]: row["marks"] for row in DATA["sources"]}
CROPS = DATA["crops"]
OPTIONS = "set_option maxRecDepth 200000\nset_option maxHeartbeats 12000000\n\n"


def source_module():
    lines = [
        "import RowSidonCertificate\n\nnamespace W91.FiniteSidonSources\n\n",
        "open W91.RowSidonCertificate\n\n", OPTIONS,
    ]
    for name, marks in SOURCES.items():
        sums = [a+b for i, a in enumerate(marks) for b in marks[i:]]
        if marks != sorted(set(marks)) or len(set(sums)) != len(sums):
            raise ValueError(f"invalid source {name}")
        lines += [
            f"def source{name} : List ℕ := {marks}\n\n",
            f"theorem source{name}_sidon : IsSidon (source{name}.toFinset : Set ℕ) :=\n",
            f"  sidon_of_rows (xs := source{name}) (by decide +kernel)\n\n",
        ]
    lines.append("end W91.FiniteSidonSources\n")
    return "".join(lines)


def family_modules():
    expected = list(range(6, 200))
    if [row["m"] for row in CROPS] != expected:
        raise ValueError("missing or repeated size")
    outputs = {}
    groups = [CROPS[i:i+8] for i in range(0, len(CROPS), 8)]
    ns = "namespace W91.FiniteSidonFamily\n\n"
    end = "\nend W91.FiniteSidonFamily\n"
    intervals = []
    for group in groups:
        lo, hi = group[0]["m"], group[-1]["m"]
        name = f"FiniteSidonCrop{lo:03d}to{hi:03d}"
        intervals.append((lo, hi, name))
        lines = ["import SidonCropBounds\nimport Mathlib.Tactic.IntervalCases\n\n",
                 ns, "open W91.FiniteSidonSources\n\n", OPTIONS]
        for row in group:
            m, source, start, offset = (row[k] for k in ("m", "source", "start_index", "translation_offset"))
            marks = [a-offset for a in SOURCES[source][start:start+m]]
            if len(marks) != m or marks != sorted(set(marks)) or marks[0] != 1 or marks[-1] != row["width"] or marks[-1] > (m-1)**2-5:
                raise ValueError(f"invalid crop of size {m}")
            lines.extend([f"theorem size{m} : sizeBound {m} :=\n",
                          f"  size_of_crop source{source} {m} {start} {offset} source{source}_sidon\n",
                          "    (by rfl) (by decide +kernel)\n\n"])
        lines.extend([f"theorem block{lo}_{hi} (m : ℕ) (hl : {lo} ≤ m) (hh : m ≤ {hi}) : sizeBound m := by\n",
                      "  interval_cases m\n"])
        lines.extend(f"  · exact size{row['m']}\n" for row in group)
        outputs[name] = "".join(lines) + end
    lines = [f"import {name}\n" for lo, hi, name in intervals]
    lines.extend(["import Mathlib.Data.Nat.Sqrt\n\n", ns, OPTIONS])
    blocks = [list(range(lo, hi+1)) for lo, hi, name in intervals]
    lines += [
        "/-- Each of the 194 sizes has a certified integer Sidon ruler at the indicated endpoint. -/\n",
        "theorem all_sizes (m : ℕ) (hl : 6 ≤ m) (hh : m ≤ 199) :\n",
        "    m ≤ (Finset.Icc 1 ((m-1)^2-5) : Finset ℕ).maxSidonSubsetCard := by\n",
    ]
    for blk in blocks[:-1]:
        lo,hi=blk[0],blk[-1]
        lines += [f"  by_cases h{hi} : m ≤ {hi}\n",f"  · exact block{lo}_{hi} m (by omega) h{hi}\n"]
    lo,hi=blocks[-1][0],blocks[-1][-1]
    lines.append(f"  exact block{lo}_{hi} m (by omega) hh\n\n")
    lines += [
        "private theorem maxSidon_Icc_mono {M N : ℕ} (hmn : M ≤ N) :\n",
        "    (Finset.Icc 1 M : Finset ℕ).maxSidonSubsetCard ≤ (Finset.Icc 1 N : Finset ℕ).maxSidonSubsetCard := by\n",
        "  classical\n  unfold Finset.maxSidonSubsetCard\n  apply Finset.sup_le\n  intro S hS\n",
        "  obtain ⟨hpow,hSsidon⟩ := Finset.mem_filter.mp hS\n",
        "  apply Finset.le_sup (f := Finset.card)\n  apply Finset.mem_filter.mpr\n",
        "  refine ⟨Finset.mem_powerset.mpr ((Finset.mem_powerset.mp hpow).trans ?_), hSsidon⟩\n",
        "  intro a ha\n  obtain ⟨hl,hr⟩ := Finset.mem_Icc.mp ha\n  exact Finset.mem_Icc.mpr ⟨hl, hr.trans hmn⟩\n\n",
        "/-- Uniform lower bound for every one of the 39,576 interval lengths in the stated range. -/\n",
        "theorem all_intervals (N : ℕ) (hl : 20 ≤ N) (hh : N ≤ 39595) :\n",
        "    (N+5).sqrt + 1 ≤ (Finset.Icc 1 N : Finset ℕ).maxSidonSubsetCard := by\n",
        "  have s0 : 5 ≤ (N+5).sqrt := Nat.le_sqrt'.2 (show 25 ≤ N+5 by omega)\n",
        "  have s1 : (N+5).sqrt < 199 := Nat.sqrt_lt'.2 (show N+5 < 39601 by omega)\n",
        "  have hfit : (((N+5).sqrt+1-1)^2-5) ≤ N := by\n",
        "    rw [Nat.add_sub_cancel]\n    have hsq := Nat.sqrt_le' (N+5)\n    omega\n",
        "  exact (all_sizes ((N+5).sqrt+1) (by omega) (by omega)).trans (maxSidon_Icc_mono hfit)\n\n",
        "end W91.FiniteSidonFamily\n",
    ]
    outputs["FiniteSidonFamily"] = "".join(lines)
    return outputs


if __name__ == "__main__":
    (HERE / "FiniteSidonSources.lean").write_text(source_module())
    for module, content in family_modules().items():
        (HERE / (module + ".lean")).write_text(content)
