"""Render two complete sparse width-22 and width-23 catalogues as ordinary Lean data."""
import argparse
import hashlib
import json
from pathlib import Path


def high_masks(width, count):
    end = 1 << width
    mask = (1 << count) - 1
    while mask < end:
        if not any(mask & (mask >> d) & (mask >> (2*d)) & (mask >> (3*d))
                   for d in range(1, (width-1)//3+1)):
            yield mask
        lowest = mask & -mask
        next_prefix = mask + lowest
        mask = next_prefix | (((next_prefix ^ mask) // lowest) >> 2)


def sparse(masks, base=0):
    if len(masks) == 1:
        return f"(.item {masks[0]})"
    mid = len(masks)//2
    cut = masks[mid]
    return (f"(.branch {cut-base} " + sparse(masks[:mid], base) + "\n  " +
            sparse(masks[mid:], cut) + ")")


def render():
    modules = ["import CompressedCatalogue", "", "namespace Erdos142Interval90.DenseCatalogue",
               "", "open FourTermInterval FourTermInterval.Extrema Erdos142Interval90.TruthColumns",
               "", "set_option maxRecDepth 65536", "set_option maxHeartbeats 0", ""]
    receipt = {}
    for n,k,length in [(23,14,12), (22,13,210)]:
        words = list(high_masks(n,k))
        assert len(words) == length and words == sorted(set(words))
        raw = "".join(f"{m}\n" for m in words).encode()
        receipt[str(n)] = {"population":k, "number":len(words),
                           "sorted_decimal_sha256":hashlib.sha256(raw).hexdigest()}
        name = f"catalogue{n}"
        modules.extend([
            f"def {name} : Catalogue :=", "  " + sparse(words), "",
            f"theorem size{n} : {name}.size = {length} := by decide +kernel", "",
            f"theorem cover{n} : classify id {name}.words {n} 0 [] 0 {k} = true := by",
            "  decide +kernel", "",
            f"/-- Every progression-free {k}-point set of width {n} has one of these {length} masks. -/",
            f"theorem census{n} {{s : Nat → Bool}} (hf : Free s {n}) (num : count s 0 {n} = {k}) :",
            f"    ∃ i < {length}, {name}.entry i = mask s 0 {n} := by",
            f"  simpa only [size{n}] using {name}.census_of_search hf (Nat.le_of_eq num.symm) cover{n}", "",
            f"#print axioms census{n}", ""])
    modules.extend(["end Erdos142Interval90.DenseCatalogue", ""])
    return "\n".join(modules), receipt


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("destination", type=Path)
    a = ap.parse_args()
    module, audit = render()
    a.destination.write_text(module)
    print(json.dumps(audit, indent=2))
