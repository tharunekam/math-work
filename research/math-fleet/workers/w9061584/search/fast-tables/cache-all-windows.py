#!/usr/bin/env python3
"""Install the complete exact W84 prime-window cache on a fresh accelerated evaluator."""
from math import isqrt, prod
from pathlib import Path
import sys

root=Path(sys.argv[1])
primes=[n for n in range(2,7002) if all(n%d for d in range(2,isqrt(n)+1))]
limits={4:233,5:102,3:572,6:63,2:572,7:28,8:15,9:8}
def page_tree(values,base=0):
    if len(values)==1:
        return hex(values[0])
    k=len(values)//2
    return f"(if page < {base+k} then {page_tree(values[:k],base)} else {page_tree(values[k:],base+k)})"
def span(names):
    if len(names)==1: return names[0]
    k=len(names)//2
    return f"(joinSpans {span(names[:k])} {span(names[k:])})"
data=["/-- Each cached numerator and denominator is certified by FullFloorSound. -/"]
proof=["""import W9061584.Evaluator
import W9061584.RangeProof

namespace W9061584.Search

private def batchOK (f : ℕ → Bool) (lo len : ℕ) : Bool :=
  (List.range len).all fun i => f (lo+i)

private theorem batchSpan {f : ℕ → Bool} {lo len : ℕ} (h : batchOK f lo len = true) :
    checkedSpan f lo (lo+len) := by
  intro j hl hh
  have ha := List.all_eq_true.mp h (j-lo) (List.mem_range.mpr (by omega))
  simpa only [show lo+(j-lo) = j by omega] using ha
"""]
for m,limit in limits.items():
    values=[(prod(primes[j:j+m]),prod(p-1 for p in primes[j:j+m])) for j in range(limit)]
    bits=max(x.bit_length() for x,_ in values)
    assert bits <= 50
    pages=[]
    for start in range(0,limit,32):
        page=sum((x|(y<<bits))<<(2*bits*j) for j,(x,y) in enumerate(values[start:start+32]))
        pages.append(page)
    for j,(x,y) in enumerate(values):
        w=pages[j//32]>>(2*bits*(j%32))
        assert (w%2**bits,(w>>bits)%2**bits)==(x,y)
    data.append(f"private def floorWords{m} (page : ℕ) : ℕ :=\n  {page_tree(pages)}")
    data.append(f"def floorCache{m} (i : ℕ) : ℕ × ℕ :=\n  let w := floorWords{m} (i/32) >>> ({2*bits}*(i%32))\n  (w%{2**bits}, (w >>> {bits})%{2**bits})")
    proof.append(f"private def ok{m} (i : ℕ) : Bool := decide (floorCache{m} i = floorPair i {m})")
    leaves=[]
    for lo in range(0,limit,16):
        n=min(16,limit-lo)
        name=f"floorBlock{m}_{lo}"
        proof.append(f"private theorem {name} : batchOK ok{m} {lo} {n} = true := by decide +kernel")
        leaves.append(f"(batchSpan {name})")
    proof.append(f"private theorem floorSpan{m} : checkedSpan ok{m} 0 {limit} :=\n  {span(leaves)}")
    proof.append(f"private theorem floorHit{m} {{i : ℕ}} (h : i < {limit}) : floorCache{m} i = floorPair i {m} :=\n  of_decide_eq_true (floorSpan{m} i (Nat.zero_le _) h)")
body="floorPair i m"
for m,limit in reversed(list(limits.items())):
    body=f"if m = {m} then (if i < {limit} then floorCache{m} i else floorPair i m) else\n  "+body
data.append("def fastFloor (i m : ℕ) : ℕ × ℕ :=\n  "+body)
declarations="\n\n".join(data)+"\n\n"
ev=root/"Evaluator.lean"
s=ev.read_text()
assert s.count("def viable (")==s.count("let h := floorPair i m")==1 and "def fastFloor " not in s
ev.write_text(s.replace("def viable (",declarations+"def viable (",1).replace("let h := floorPair i m","let h := fastFloor i m",1))
t="theorem fastFloor_eq (i m : ℕ) : fastFloor i m = floorPair i m := by\n"
for m,limit in limits.items():
    t+=f"  by_cases h{m} : m = {m}\n  · subst m\n    by_cases hi : i < {limit}\n    · simpa [fastFloor,hi] using floorHit{m} hi\n    · simp [fastFloor,hi]\n"
t+="  simp [fastFloor,"+",".join("h"+str(m) for m in limits)+"]"
proof += [t,"end W9061584.Search\n"]
(root/"FullFloorSound.lean").write_text("\n\n".join(proof))
path=root/"FloorSound.lean"
s=path.read_text()
assert s.count("rw [floorPair_eq]")==1
path.write_text("import W9061584.FullFloorSound\n"+s.replace("rw [floorPair_eq]","rw [fastFloor_eq, floorPair_eq]"))
