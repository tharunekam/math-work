#!/usr/bin/env python3
"""Cache the first 64 by seven floor-pairs, certifying every transported integer."""
from math import isqrt, prod
from pathlib import Path
import sys

here = Path(sys.argv[1])
primes = [n for n in range(2, 390) if all(n % d for d in range(2, isqrt(n) + 1))]
bits = 72
slots = 56
fields = []
for i in range(64):
    for m in range(2, 9):
        window = primes[i:i+m]
        a, b = prod(window), prod(p-1 for p in window)
        assert len(window) == m and 0 < b < a < 2**bits
        fields.append(a | (b << bits))
assert len(fields) == 448
pages = [sum(fields[k+j] << (2*bits*j) for j in range(slots)) for k in range(0, 448, slots)]
def scalar(lo, hi, pad):
    if hi-lo == 1:
        return pad + hex(pages[lo]) + "\n"
    mid = (lo+hi)//2
    return pad + f"if p < {mid} then\n" + scalar(lo, mid, pad+"  ") + pad + "else\n" + scalar(mid, hi, pad+"  ")
cache = ("/-- Every product pair used by this cache is checked in FloorCacheSound. -/\n"
         "private def floorPage (p : ℕ) : ℕ :=\n" + scalar(0,len(pages),"  ") +
         "\ndef cachedPair (k : ℕ) : ℕ × ℕ :=\n"
         "  let z := floorPage (k/56) >>> (144*(k%56))\n"
         "  (z % 4722366482869645213696, (z >>> 72) % 4722366482869645213696)\n\n"
         "def fastFloor (i m : ℕ) : ℕ × ℕ :=\n"
         "  if i < 64 ∧ 2 ≤ m ∧ m ≤ 8 then cachedPair (7*i + (m-2)) else floorPair i m\n\n")
path = here/"Evaluator.lean"
src = path.read_text()
assert src.count("def viable (") == src.count("let h := floorPair i m") == 1
path.write_text(src.replace("def viable (", cache + "def viable (", 1).replace("let h := floorPair i m", "let h := fastFloor i m", 1))
def merge(a,b):
    if b==a+1: return f"(interval_of_block block{a})"
    mid=(a+b)//2
    return f"(joinSpans {merge(a,mid)} {merge(mid,b)})"
proof = """import W9061584.Evaluator
import W9061584.RangeProof

namespace W9061584.Search

private def cachedOK (k : ℕ) : Bool :=
  decide (cachedPair k = floorPair (k/7) (2+k%7))

private def cacheBlock (a : ℕ) : Bool := (List.range 16).all fun j => cachedOK (a+j)

private theorem interval_of_block {a : ℕ} (h : cacheBlock a = true) :
    checkedSpan cachedOK a (a+16) := by
  intro i hl hu
  have hp := List.all_eq_true.mp h (i-a) (List.mem_range.mpr (by omega))
  simpa only [show a+(i-a) = i by omega] using hp

"""
for i in range(28):
    proof += f"private theorem block{i} : cacheBlock {16*i} = true := by decide +kernel\n"
proof += "\nprivate theorem all_cached : checkedSpan cachedOK 0 448 :=\n  "+merge(0,28)+"\n"
proof += """
theorem fastFloor_eq (i m : ℕ) : fastFloor i m = floorPair i m := by
  by_cases h : i < 64 ∧ 2 ≤ m ∧ m ≤ 8
  · rw [fastFloor, if_pos h]
    have good := all_cached (7*i+(m-2)) (Nat.zero_le _) (by omega)
    have v := of_decide_eq_true good
    have hdiv : (7*i+(m-2))/7 = i := by omega
    have hmod : 2+(7*i+(m-2))%7 = m := by omega
    simpa only [hdiv,hmod] using v
  · rw [fastFloor, if_neg h]

end W9061584.Search
"""
(here/"FloorCacheSound.lean").write_text(proof)
path = here/"FloorSound.lean"
src = path.read_text()
assert src.count("rw [floorPair_eq]") == 1
path.write_text("import W9061584.FloorCacheSound\n"+src.replace("rw [floorPair_eq]", "rw [fastFloor_eq, floorPair_eq]"))
