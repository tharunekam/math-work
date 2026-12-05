#!/usr/bin/env python3
"""Generate compact integer Sidon certificates for every size from 200 through 313."""
import argparse
import hashlib
import json
from math import gcd
from pathlib import Path

from generate_phase_integer_powers import ARCHIVE_SHA256, recover, validate

LO, HI = 200, 313
BYTE_OPTIONS = "set_option maxRecDepth 200000\nset_option maxHeartbeats 12000000\n\n"


def modulus_hits(row):
    q, p, k, h, t, n, u, v = row
    if k > 1:
        return recover(row)[1]
    assert q == p and h == 0
    u0, v0 = u, v
    hits = []
    for i in range(q*q-1):
        if u == 1:
            hits.append(i)
        u, v = v, (t*v-n*u) % p
    assert (u, v) == (u0, v0) and len(hits) == q and min(hits) >= 2*q+3
    return hits


def select_crops(raw):
    rows = [tuple(map(int, line.split())) for line in raw.splitlines()]
    assert len(rows) == 6631
    archive = {row[0]: modulus_hits(row) for row in rows if LO <= row[0] <= HI+24}
    # Enumerate the cuts admitting each crop, then reuse the most helpful full
    # ruler. Each retained cut is checked independently against the literal list.
    options = {}
    for q, hits in archive.items():
        mod = q*q-1
        for d in range(1,20):
            if gcd(d, mod) != 1:
                continue
            marks = sorted(d*i % mod for i in hits)
            twice = marks + [v+mod for v in marks]
            masks = [0]*q
            for m in range(max(LO,q-25), min(q,HI)+1):
                bit = 1 << (m-LO)
                limit = (m-1)**2-5
                for start in range(q):
                    if twice[start+m-1]-twice[start]+1 <= limit:
                        for shift in range(q-m+1):
                            masks[(start-shift)%q] |= bit
            for pivot,mask in enumerate(masks):
                if mask:
                    options[q,d,pivot] = mask
    missing = (1 << (HI-LO+1))-1
    sources, crops = {}, {}
    while missing:
        # Prefer the cheapest full source where the new-size coverage is tied.
        (q,d,pivot), mask = max(options.items(), key=lambda item:
            ((item[1]&missing).bit_count(), -item[0][0], -item[0][1], -item[0][2]))
        assert mask & missing, "the candidate list did not cover the range"
        mod = q*q-1
        marks = sorted(d*i % mod for i in archive[q])
        twice = marks + [v+mod for v in marks]
        name = f"q{q}d{d}c{pivot}"
        source = [v-twice[pivot]+1 for v in twice[pivot:pivot+q]]
        validate(source)
        sources[name] = source
        for m in range(LO,HI+1):
            if not (missing & mask) & (1 << (m-LO)):
                continue
            width,start = min((source[j+m-1]-source[j]+1,j) for j in range(q-m+1))
            shift = source[start]-1
            crop = [a-shift for a in source[start:start+m]]
            assert len(crop) == m and crop[0] == 1 and crop[-1] == width <= (m-1)**2-5
            validate(crop)
            crops[m] = dict(size=m, source=name, start=start, offset=shift, width=width)
        missing &= ~mask
    return sources, [crops[m] for m in range(LO, HI+1)]


def source_text(sources):
    lines = ["import RowSidonCertificate\n\nnamespace W91.PhaseArchive.CropSources\n\n",
             "open W91.RowSidonCertificate\n\n", BYTE_OPTIONS]
    for name, marks in sources.items():
        groups = [", ".join(map(str, marks[i:i+12])) for i in range(0,len(marks),12)]
        lines.append(f"def {name} : List ℕ := [\n  " + ",\n  ".join(groups) + "]\n\n")
        lines.append(f"theorem {name}_sidon : IsSidon ({name}.toFinset : Set ℕ) :=\n"
                     f"  sidon_of_rows (xs := {name}) (by decide +kernel)\n\n")
    return "".join(lines)+"end W91.PhaseArchive.CropSources\n"


def modules(sources, crops):
    outputs, source_module = {}, {}
    for i in range(0,len(sources),4):
        names = list(sources)[i:i+4]
        name = f"PhaseCropSources{i//4+1:02d}"
        outputs[name] = source_text({n:sources[n] for n in names})
        source_module.update({n:name for n in names})
    blocks = []
    for i in range(0,len(crops),8):
        group = crops[i:i+8]
        lo, hi = group[0]["size"], group[-1]["size"]
        fname = f"PhaseCrop{lo}To{hi}"
        blocks.append((lo,hi,fname))
        imports = sorted({source_module[c["source"]] for c in group})
        lines = [f"import {name}\n" for name in imports]
        lines.extend(["import SidonCropBounds\nimport Mathlib.Tactic.IntervalCases\n\n",
                      "namespace W91.PhaseArchive.Crops\n\n",
                      "open W91.FiniteSidonFamily W91.PhaseArchive.CropSources\n\n", BYTE_OPTIONS])
        for row in group:
            m, src, start, offset = (row[k] for k in ("size","source","start","offset"))
            lines.append(f"theorem size{m} : sizeBound {m} :=\n"
                         f"  size_of_crop {src} {m} {start} {offset} {src}_sidon\n"
                         "    (by rfl) (by decide +kernel)\n\n")
        lines.append(f"theorem block{lo}_{hi} (m : ℕ) (hl : {lo} ≤ m) (hh : m ≤ {hi}) : sizeBound m := by\n"
                     "  interval_cases m\n")
        lines.extend(f"  · exact size{m}\n" for m in range(lo,hi+1))
        outputs[fname] = "".join(lines)+"\nend W91.PhaseArchive.Crops\n"
    lines = [f"import {name}\n" for _,_,name in blocks]
    lines.extend(["\nnamespace W91.PhaseArchive.Crops\n\n",
                  "/-- Explicit integer Sidon rulers cover every size in this range. -/\n",
                  f"theorem every_size (m : ℕ) (hl : {LO} ≤ m) (hh : m ≤ {HI}) :\n"
                  "    m ≤ (Finset.Icc 1 ((m-1)^2-5) : Finset ℕ).maxSidonSubsetCard := by\n"])
    for lo,hi,_ in blocks[:-1]:
        lines.append(f"  by_cases h{hi} : m ≤ {hi}\n"
                     f"  · exact block{lo}_{hi} m (by omega) h{hi}\n")
    lo,hi,_ = blocks[-1]
    lines.append(f"  exact block{lo}_{hi} m (by omega) hh\n\nend W91.PhaseArchive.Crops\n")
    outputs["PhaseCrops200To313"] = "".join(lines)
    outputs["PhaseCropInterval"] = """import PhaseCrops200To313
import FiniteSidonFamily
import Mathlib.Data.Nat.Sqrt

namespace W91.PhaseArchive.Crops

/-- The earlier 194 crops and the following 114 crops have adjacent size ranges. -/
theorem all_sizes (m : ℕ) (hl : 6 ≤ m) (hh : m ≤ 313) :
    m ≤ (Finset.Icc 1 ((m-1)^2-5) : Finset ℕ).maxSidonSubsetCard := by
  by_cases h : m ≤ 199
  · exact W91.FiniteSidonFamily.all_sizes m hl h
  · exact every_size m (by omega) hh

private theorem interval_mono {a b : ℕ} (hab : a ≤ b) :
    (Finset.Icc 1 a : Finset ℕ).maxSidonSubsetCard ≤ (Finset.Icc 1 b : Finset ℕ).maxSidonSubsetCard := by
  classical
  unfold Finset.maxSidonSubsetCard
  apply Finset.sup_le
  intro S hS
  obtain ⟨hpow, hs⟩ := Finset.mem_filter.mp hS
  apply Finset.le_sup (f := Finset.card)
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_powerset.mpr ((Finset.mem_powerset.mp hpow).trans ?_), hs⟩
  intro a ha
  obtain ⟨hl,hr⟩ := Finset.mem_Icc.mp ha
  exact Finset.mem_Icc.mpr ⟨hl, hr.trans hab⟩

/-- The endpoint bound yields a ruler for each of the 97,944 interval lengths. -/
theorem all_intervals (N : ℕ) (hl : 20 ≤ N) (hh : N ≤ 97963) :
    (N+5).sqrt + 1 ≤ (Finset.Icc 1 N : Finset ℕ).maxSidonSubsetCard := by
  have s0 : 5 ≤ (N+5).sqrt := Nat.le_sqrt'.2 (show 25 ≤ N+5 by omega)
  have s1 : (N+5).sqrt < 313 := Nat.sqrt_lt'.2 (show N+5 < 97969 by omega)
  have hfit : (((N+5).sqrt+1-1)^2-5) ≤ N := by
    rw [Nat.add_sub_cancel]
    have hsq := Nat.sqrt_le' (N+5)
    omega
  exact (all_sizes ((N+5).sqrt+1) (by omega) (by omega)).trans (interval_mono hfit)

end W91.PhaseArchive.Crops
"""
    return outputs


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("archive",type=Path)
    ap.add_argument("out",type=Path)
    args=ap.parse_args()
    raw=args.archive.read_bytes()
    assert hashlib.sha256(raw).hexdigest()==ARCHIVE_SHA256
    sources,crops=select_crops(raw)
    args.out.mkdir(exist_ok=True, parents=True)
    generated=modules(sources,crops)
    for name,s in generated.items():
        (args.out/(name+".lean")).write_text(s,encoding="utf-8")
    receipt={"archive_sha256":ARCHIVE_SHA256,
             "source_index_encoding":"q{order}d{invertible multiplier}c{zero-based cut rank}",
             "source_count":len(sources), "orders":[LO,HI], "sizes_checked":len(crops),
             "integer_differences_checked":sum(c["size"]*(c["size"]-1)//2 for c in crops),
             "integer_unordered_sums_checked":sum(c["size"]*(c["size"]+1)//2 for c in crops),
             "crops":crops,
             "module_sha256":{n:hashlib.sha256(s.encode()).hexdigest() for n,s in generated.items()}}
    (args.out/"phase_crop_replay.json").write_text(json.dumps(receipt,indent=2)+"\n")
    print("sources",len(sources),"modules",len(generated),"crops",len(crops),
          "differences",receipt["integer_differences_checked"])


if __name__=="__main__":
    main()
