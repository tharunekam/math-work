import W9061584.Evaluator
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

private theorem block0 : cacheBlock 0 = true := by decide +kernel
private theorem block1 : cacheBlock 16 = true := by decide +kernel
private theorem block2 : cacheBlock 32 = true := by decide +kernel
private theorem block3 : cacheBlock 48 = true := by decide +kernel
private theorem block4 : cacheBlock 64 = true := by decide +kernel
private theorem block5 : cacheBlock 80 = true := by decide +kernel
private theorem block6 : cacheBlock 96 = true := by decide +kernel
private theorem block7 : cacheBlock 112 = true := by decide +kernel
private theorem block8 : cacheBlock 128 = true := by decide +kernel
private theorem block9 : cacheBlock 144 = true := by decide +kernel
private theorem block10 : cacheBlock 160 = true := by decide +kernel
private theorem block11 : cacheBlock 176 = true := by decide +kernel
private theorem block12 : cacheBlock 192 = true := by decide +kernel
private theorem block13 : cacheBlock 208 = true := by decide +kernel
private theorem block14 : cacheBlock 224 = true := by decide +kernel
private theorem block15 : cacheBlock 240 = true := by decide +kernel
private theorem block16 : cacheBlock 256 = true := by decide +kernel
private theorem block17 : cacheBlock 272 = true := by decide +kernel
private theorem block18 : cacheBlock 288 = true := by decide +kernel
private theorem block19 : cacheBlock 304 = true := by decide +kernel
private theorem block20 : cacheBlock 320 = true := by decide +kernel
private theorem block21 : cacheBlock 336 = true := by decide +kernel
private theorem block22 : cacheBlock 352 = true := by decide +kernel
private theorem block23 : cacheBlock 368 = true := by decide +kernel
private theorem block24 : cacheBlock 384 = true := by decide +kernel
private theorem block25 : cacheBlock 400 = true := by decide +kernel
private theorem block26 : cacheBlock 416 = true := by decide +kernel
private theorem block27 : cacheBlock 432 = true := by decide +kernel

private theorem all_cached : checkedSpan cachedOK 0 448 :=
  (joinSpans (joinSpans (joinSpans (joinSpans (interval_of_block block0) (joinSpans (interval_of_block block1) (interval_of_block block2))) (joinSpans (joinSpans (interval_of_block block3) (interval_of_block block4)) (joinSpans (interval_of_block block5) (interval_of_block block6)))) (joinSpans (joinSpans (interval_of_block block7) (joinSpans (interval_of_block block8) (interval_of_block block9))) (joinSpans (joinSpans (interval_of_block block10) (interval_of_block block11)) (joinSpans (interval_of_block block12) (interval_of_block block13))))) (joinSpans (joinSpans (joinSpans (interval_of_block block14) (joinSpans (interval_of_block block15) (interval_of_block block16))) (joinSpans (joinSpans (interval_of_block block17) (interval_of_block block18)) (joinSpans (interval_of_block block19) (interval_of_block block20)))) (joinSpans (joinSpans (interval_of_block block21) (joinSpans (interval_of_block block22) (interval_of_block block23))) (joinSpans (joinSpans (interval_of_block block24) (interval_of_block block25)) (joinSpans (interval_of_block block26) (interval_of_block block27))))))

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
