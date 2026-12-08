module
prelude
public import RowClosure
public import WitegPruneSound
public import Init.Data.Prod
@[expose] public section
namespace WitegRow5849
open WitegForest WitegPrimePoolCover WitegPruneArithmetic

theorem lowerFlag_sound {s : State} (h : lowerFlag s = true) :
    s.ratio.lt WitegForest.target = false := by
  obtain ⟨r,hr,hmatch⟩ := List.any_eq_true.mp h
  obtain ⟨num,den⟩ := Bool.and_eq_true_iff.mp hmatch
  have low := List.all_eq_true.mp WitegPruneRow5849.checked.2.1 r hr
  have order := lower_cross_product low
  rw [beq_iff_eq.mp num,beq_iff_eq.mp den] at order
  exact decide_eq_false (Nat.not_lt.mpr order)

theorem upperFlag_witness {s : State} (flag : upperFlag s = true) :
    ∃ l ∈ WitegPruneRow5849.levels, ∃ b ∈ l.blocks, ∃ o ∈ b.rows,
      2^l.exponent = effective s ∧ b.floors.map Prod.fst = s.tags ∧
      2^o.rawExponent = s.lower ∧ o.ratio.num = s.ratio.num ∧
      o.ratio.den = s.ratio.den ∧ o.upperLeaf = true := by
  obtain ⟨l,hl,hit⟩ := List.any_eq_true.mp flag
  obtain ⟨eff,bfound⟩ := Bool.and_eq_true_iff.mp hit
  obtain ⟨b,hb,bhit⟩ := List.any_eq_true.mp bfound
  obtain ⟨tags,ofound⟩ := Bool.and_eq_true_iff.mp bhit
  obtain ⟨o,ho,keep⟩ := List.any_eq_true.mp ofound
  obtain ⟨firstTwo,den⟩ := Bool.and_eq_true_iff.mp keep
  obtain ⟨firstTwo,num⟩ := Bool.and_eq_true_iff.mp firstTwo
  obtain ⟨leaf,raw⟩ := Bool.and_eq_true_iff.mp firstTwo
  exact ⟨l,hl,b,hb,o,ho,beq_iff_eq.mp eff,beq_iff_eq.mp tags,beq_iff_eq.mp raw,
    beq_iff_eq.mp num,beq_iff_eq.mp den,leaf⟩

/-- A flagged upper state has a single matching block with validated
geometric tag floors and the strict checked arithmetic comparison in its
actual stored (unscaled) coordinates. -/
theorem upperFlag_sound {s : State} (flag : upperFlag s = true) :
    ∃ l ∈ WitegPruneRow5849.levels, ∃ b ∈ l.blocks, ∃ es : List (List Entry),
      2^l.exponent = effective s ∧ b.floors.map Prod.fst = s.tags ∧
      checkedFloors WitegPruneRow5849.cfg.w (effective s) (2^WitegPruneRow5849.cfg.zExp)
        s.tags es b.floors = true ∧
      (s.ratio.num*(blockCap l b).num)*WitegForest.target.den <
        WitegForest.target.num*(s.ratio.den*(blockCap l b).den) := by
  obtain ⟨l,hl,b,hb,o,ho,effective_eq,tags_eq,_,num,den,leaf⟩ := upperFlag_witness flag
  have checkedO := observation_at WitegPruneRow5849.checked.2.2.1 hl hb ho
  have lt := upper_cross_product checkedO leaf
  rw [num,den] at lt
  obtain ⟨es,cs⟩ := all_arithmetic_floors l hl b hb
  rw [effective_eq,tags_eq] at cs
  exact ⟨l,hl,b,hb,es,effective_eq,tags_eq,cs,lt⟩
#print axioms lowerFlag_sound
#print axioms upperFlag_sound
end WitegRow5849
