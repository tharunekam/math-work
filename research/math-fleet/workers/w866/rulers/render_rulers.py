"""Render the integer coordinates and consecutive crop witnesses as Lean data."""
import argparse
import json
from pathlib import Path

def source_module(items):
    lines = ["import CropBounds", "", "namespace W866.SidonCrops", "",
             "set_option maxRecDepth 200000", "set_option maxHeartbeats 12000000", ""]
    for name, marks in items:
        if not name.isalnum():
            raise ValueError("Unexpected source identifier")
        lines.append(f"private def marks_{name} : List ℕ := [")
        chunks = [", ".join(map(str, marks[i:i+12])) for i in range(0, len(marks), 12)]
        lines.append("  " + ",\n  ".join(chunks) + "]")
        lines.extend(["", f"def {name} : Ruler :=",
            f"  ⟨marks_{name}, W91.RowSidonCertificate.sidon_of_rows (xs := marks_{name}) (by decide +kernel)⟩", ""])
    return "\n".join(lines + ["end W866.SidonCrops", ""])

def render(data):
    lo, hi, pad = data["lo"], data["hi"], data["padding"]
    sources = sorted(data["sources"].items())
    modules = {}
    location = {}
    for i in range(0, len(sources), 2):
        name = f"Rulers{i//2+1:02d}"
        pair = sources[i:i+2]
        modules[name] = source_module(pair)
        location.update({key: name for key, _ in pair})
    blocks = []
    for start in range(lo, hi+1, 20):
        stop = min(start+20, hi+1)
        items = [data["crops"][str(m)] for m in range(start, stop)]
        imports = sorted({location[item[0]] for item in items})
        lines = [*(f"import {name}" for name in imports), "", "namespace W866.SidonCrops",
                 "", "set_option maxRecDepth 200000", "set_option maxHeartbeats 12000000", "",
                 f"private def cuts : List Cut := ["]
        lines.append("  " + ",\n  ".join(f"⟨{ruler}, {index}, {shift}⟩"
                                      for ruler, index, shift, width in items) + "]")
        lines.extend(["", f"theorem cropRange{start} : ∀ m : ℕ, {start} ≤ m → m < {stop} →",
                      f"    m ≤ capacity ((m-1)^2-{pad}) :=",
                      f"  checks_sound {pad} cuts {start} (by decide +kernel)", "", "end W866.SidonCrops", ""])
        module = f"CropRange{start}"
        modules[module] = "\n".join(lines)
        blocks.append((module, start, stop))
    lines = [*(f"import {name}" for name, _, _ in blocks), "", "namespace W866.SidonCrops", "",
             f"theorem all_sizes (m : ℕ) (low : {lo} ≤ m) (high : m ≤ {hi}) :",
             f"    m ≤ capacity ((m-1)^2-{pad}) := by"]
    for _, start, stop in blocks[:-1]:
        lines.extend([f"  by_cases h{stop} : m < {stop}",
                      f"  · exact cropRange{start} m (by omega) h{stop}"])
    lines.append(f"  exact cropRange{blocks[-1][1]} m (by omega) (by omega)")
    for shift, label in [(pad, "strengthened"), (5, "continuation")]:
        lower = (lo-1)**2 - shift
        upper = hi**2 - shift - 1
        lines.extend(["", f"theorem {label} (N : ℕ) (low : {lower} ≤ N) (high : N ≤ {upper}) :",
                      f"    (N+{shift}).sqrt+1 ≤ capacity N := by",
                      f"  apply interval_of_sizes (lo := {lo-1}) (hi := {hi})"])
        if shift == pad:
            lines.append("  · exact all_sizes")
        else:
            lines.extend(["  · intro m hl hr", "    exact (all_sizes m hl hr).trans (capacity_mono (by omega))"])
        lines.extend(["  · norm_num at * <;> omega", "  · norm_num at * <;> omega"])
    lines.extend(["", "end W866.SidonCrops", ""])
    modules["CertifiedIntervals"] = "\n".join(lines)
    return modules

if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("certificate", type=Path)
    parser.add_argument("out", type=Path)
    args = parser.parse_args()
    args.out.mkdir(parents=True, exist_ok=True)
    for module, content in render(json.loads(args.certificate.read_bytes())).items():
        (args.out / (module + ".lean")).write_text(content)
