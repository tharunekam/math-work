/-
SPDX-License-Identifier: Apache-2.0

In a full four-level word family, the outer word length used as the
numeric seed is selected before the bounded replies. Both controlled
words remain in the original subset; the second seed may exceed any
previously determined finite maximum.
-/
import W19FourLevelExtraction

namespace W19FixedLengthPrograms
open Ordinal Set W19FreedomBounds W19BoundedFreedom W19ShortlexFreedom W19MarkedForest
open W19ForestExtraction W19FourLevelExtraction W19FreedomProgram

private def copies {A : Type} (x : A) : (n : ℕ) → Tuple A n
  | 0 => PUnit.unit
  | n+1 => toLex (x,copies x n)

def tailFamily (S : Set W4) (t : ℕ) : Set W4 := {w | w ∈ S ∧ t < w.len}

/-- Removing all outer word lengths up to a finite threshold leaves full
order type: the deleted words embed into one bounded initial segment. -/
theorem tail_full (S : Set W4) (hS : typeLT S = α 4) (t : ℕ) :
    typeLT (tailFamily S t) = α 4 := by
  let u : W4 := ⟨t+1,copies (⟨0,PUnit.unit⟩ : W3) (t+1)⟩
  have hsub : {w : W4 | w ∈ S ∧ w.len ≤ t} ⊆ Iio u := by
    intro w hw
    exact (Word.lt_iff w u).mpr (Or.inl (Nat.lt_succ_of_le hw.2))
  have hh : typeLT {w : W4 | w ∈ S ∧ w.len ≤ t} < α 4 := by
    apply (Ordinal.type_mono hsub).trans_lt
    rw [Ordinal.type_Iio_lt]
    exact (Ordinal.typein_lt_type _ _).trans_eq typeW4
  let T : Set S := {w | w.1.len ≤ t}
  have hT : typeLT T < α 4 :=
    (W19PinningLimit.type_subtype_filter S (fun w => w.len ≤ t)).trans_lt hh
  have hrem := W19PrincipalPartition.type_compl_eq_of_small hS T hT
  have href : typeLT {w : W4 | w ∈ S ∧ ¬ w.len ≤ t} = α 4 :=
    (W19PinningLimit.type_subtype_filter S (fun w => ¬ w.len ≤ t)).symm.trans hrem
  have he : tailFamily S t = {w : W4 | w ∈ S ∧ ¬ w.len ≤ t} := by
    ext w
    simp [tailFamily]
  rw [he]
  exact href

/-- All online completions have the same prespecified length, raw trace,
and marked tree shape, with membership in the original S by type. -/
def SeedSpec (S : Set W4) (seed : ℕ) (sh : Shape 4) (p : Program S (weight 4 sh)) : Prop :=
  ∀ ts r, p.Runs ts r → r.1.len = seed ∧ m4.paint r.1 ts (some sh)

theorem fixed_program (S : Set W4) (hS : typeLT S = α 4) (t : ℕ)
    (c : Shape 3) (cs : List (Shape 3)) (good : Proper 7 4 (c::cs)) :
    ∃ n > t, ∃ p : Program S (weight 4 (c::cs)), SeedSpec S n (c::cs) p := by
  let T := tailFamily S t
  let a : Ordinal.{0} := ω ^ (3 : ℕ)
  let b : Ordinal.{0} := ((ω : Ordinal.{0}) ^ (2 : ℕ)) * (7 : ℕ)
  have he : (ω : Ordinal.{0}) ^ b = (α 2) ^ (7 : ℕ) := (omegaPower_natPow _ _).symm
  have hb : 1 < (ω : Ordinal.{0}) ^ b := by
    rw [he]
    simpa only [pow_zero] using natPow_lt_natPow (alpha_big 2) (by decide : 0 < 7)
  have hba : (ω : Ordinal.{0}) ^ b < α 3 := by
    rw [he,alpha_succ 2,← Ordinal.opow_natCast]
    exact (Ordinal.opow_lt_opow_iff_right (alpha_big 2)).mpr (Ordinal.natCast_lt_omega0 7)
  have hT : typeLT T = α 4 := tail_full S hS t
  have hlarge : (α 3) ^ (cs.length+1) < typeLT T := by
    rw [hT,alpha_succ 3,← Ordinal.opow_natCast]
    exact (Ordinal.opow_lt_opow_iff_right (alpha_big 3)).mpr (Ordinal.natCast_lt_omega0 _)
  obtain ⟨n,hn⟩ := Word.bounded_freedom a b typeW3 (alpha_big 3) hb hba (alpha_principal 3)
    T cs.length hlarge
  have prev : Budget 7 2 2 m3 := next_budget 7 1 1 (by decide) m2 typeW2
    (next_budget 7 0 0 (by decide) m1 typeW1 (base_budget 7))
  have sub (d : Shape 3) (hd : d ∈ c::cs) (J : Set W3) (hJ : ω ^ b ≤ typeLT J) :
      Builds m3 J d := by
    have hgood := good.2.2 d hd
    exact prev J d hgood ((natPow_lt_natPow (alpha_big 2) hgood.2.1).trans_le (he ▸ hJ))
  obtain ⟨p,hp⟩ := forest_of_free m3 (ω ^ b) n (c::cs) (Word.slice T n) hn sub
  let embed : Word.slice T n → S := fun u => ⟨⟨n,u.1⟩,u.2.1⟩
  obtain ⟨_,r,_⟩ := p.exists_run
  refine ⟨n,r.2.2, Program.map embed p, ?_⟩
  intro ts x hx
  obtain ⟨u,hu,rfl⟩ := Program.runs_map hx
  exact ⟨rfl, c::cs,hp ts u hu,rfl⟩

theorem fixed_A (S : Set W4) (hS : typeLT S = α 4) (t : ℕ) :
    ∃ a > t, ∃ p : Program S 7, SeedSpec S a shapeA p :=
  fixed_program S hS t _ _ properA

theorem fixed_B (S : Set W4) (hS : typeLT S = α 4) (t : ℕ) :
    ∃ b > t, ∃ q : Program S 6, SeedSpec S b shapeB q :=
  fixed_program S hS t _ _ properB

end W19FixedLengthPrograms
