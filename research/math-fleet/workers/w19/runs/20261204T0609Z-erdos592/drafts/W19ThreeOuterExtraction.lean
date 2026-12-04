/-
SPDX-License-Identifier: Apache-2.0
Three ordinary word steps over an encoded bottom-word carrier return
physical W4 image programs. The bottom property is explicit and only
uses the finite natural powers required by the two shapes.
-/
import W19ThreeOuterBudget
namespace W19ThreeOuterExtraction
open Ordinal Set W19FreedomBounds W19BoundedFreedom W19ShortlexFreedom W19MarkedForest
open W19ForestExtraction W19FourLevelExtraction W19FreedomProgram W19SuffixAlphabet W19SuffixBudget W19ThreeOuterBudget

private def copies {A : Type} (x : A) : (n : ℕ) → Tuple A n
  | 0 => PUnit.unit
  | n+1 => toLex (x,copies x n)

abbrev V (δ : Ordinal.{0}) := Tower3 (Input δ)
def tailFamily (δ : Ordinal.{0}) (S : Set (V δ)) (t : ℕ) : Set (V δ) := {w | w ∈ S ∧ t < w.len}

theorem tail_full (δ : Ordinal.{0}) (S : Set (V δ)) (hS : typeLT S = rank δ 3) (t : ℕ) :
    typeLT (tailFamily δ S t) = rank δ 3 := by
  let u : V δ := ⟨t+1,copies (⟨0,PUnit.unit⟩ : Tower2 (Input δ)) (t+1)⟩
  have hsub : {w : V δ | w ∈ S ∧ w.len ≤ t} ⊆ Iio u := by
    intro w hw
    exact (Word.lt_iff w u).mpr (Or.inl (Nat.lt_succ_of_le hw.2))
  have hh : typeLT {w : V δ | w ∈ S ∧ w.len ≤ t} < rank δ 3 := by
    apply (Ordinal.type_mono hsub).trans_lt
    rw [Ordinal.type_Iio_lt]
    exact (Ordinal.typein_lt_type _ _).trans_eq (typeTower3 δ)
  let T : Set S := {w | w.1.len ≤ t}
  have hT : typeLT T < rank δ 3 :=
    (W19PinningLimit.type_subtype_filter S (fun w => w.len ≤ t)).trans_lt hh
  have hrem := W19PrincipalPartition.type_compl_eq_of_small hS T hT
  have href : typeLT {w : V δ | w ∈ S ∧ ¬ w.len ≤ t} = rank δ 3 :=
    (W19PinningLimit.type_subtype_filter S (fun w => ¬ w.len ≤ t)).symm.trans hrem
  have he : tailFamily δ S t = {w : V δ | w ∈ S ∧ ¬ w.len ≤ t} := by
    ext w
    simp [tailFamily]
  exact he ▸ href

theorem fixed_program (δ : Ordinal.{0}) (hδ : 0 < δ) (code : Input δ → W1)
    (hi : Bottom code) (S : Set (V δ)) (hS : typeLT S = rank δ 3) (t : ℕ)
    (c : Shape 3) (cs : List (Shape 3)) (good : Proper 7 4 (c::cs)) :
    ∃ n > t, ∃ p : Program (encode3 code '' S) (weight 4 (c::cs)),
      W19FixedLengthPrograms.SeedSpec (encode3 code '' S) n (c::cs) p := by
  let T := tailFamily δ S t
  let a : Ordinal.{0} := expn δ 2
  let b : Ordinal.{0} := (expn δ 1) * (7 : ℕ)
  have he : (ω : Ordinal.{0}) ^ b = (rank δ 1) ^ (7 : ℕ) := (omegaPower_natPow _ _).symm
  have hb : 1 < (ω : Ordinal.{0}) ^ b := by
    rw [he]
    simpa only [pow_zero] using natPow_lt_natPow (rank_big δ 1) (by decide : 0 < 7)
  have hba : (ω : Ordinal.{0}) ^ b < rank δ 2 := by
    rw [he,rank_succ δ 1,← Ordinal.opow_natCast]
    exact (Ordinal.opow_lt_opow_iff_right (rank_big δ 1)).mpr (Ordinal.natCast_lt_omega0 7)
  have hT : typeLT T = rank δ 3 := tail_full δ S hS t
  have hlarge : (rank δ 2) ^ (cs.length+1) < typeLT T := by
    rw [hT,rank_succ δ 2,← Ordinal.opow_natCast]
    exact (Ordinal.opow_lt_opow_iff_right (rank_big δ 2)).mpr (Ordinal.natCast_lt_omega0 _)
  obtain ⟨n,hn⟩ := Word.bounded_freedom a b (typeTower2 δ) (rank_big δ 2) hb hba
    (rank_principal δ 2) T cs.length hlarge
  let m := wordModel (wordModel (pathModel code))
  have lower := W19ThreeOuterBudget.prev δ hδ code hi
  have sub (d : Shape 3) (hd : d ∈ c::cs) (J : Set (Tower2 (Input δ))) (hJ : ω ^ b ≤ typeLT J) :
      Builds m J d := by
    have hgood := good.2.2 d hd
    exact lower J d hgood ((natPow_lt_natPow (rank_big δ 1) hgood.2.1).trans_le (he ▸ hJ))
  obtain ⟨p,hp⟩ := forest_of_free m (ω ^ b) n (c::cs) (Word.slice T n) hn sub
  let incl : Word.slice T n → S := fun u => ⟨⟨n,u.1⟩,u.2.1⟩
  obtain ⟨_,r,_⟩ := p.exists_run
  refine ⟨n,r.2.2,seed_image3 code S n (c::cs) (p.map incl) ?_⟩
  intro ts x hx
  obtain ⟨u,hu,rfl⟩ := Program.runs_map hx
  exact ⟨rfl,c::cs,hp ts u hu,rfl⟩

theorem fixed_A (δ : Ordinal.{0}) (hδ : 0 < δ) (c : Input δ → W1) (hi : Bottom c)
    (S : Set (V δ)) (hs : typeLT S = rank δ 3) (t : ℕ) :
    ∃ n > t, ∃ p : Program (encode3 c '' S) 7, W19FixedLengthPrograms.SeedSpec (encode3 c '' S) n shapeA p :=
  fixed_program δ hδ c hi S hs t _ _ properA

theorem fixed_B (δ : Ordinal.{0}) (hδ : 0 < δ) (c : Input δ → W1) (hi : Bottom c)
    (S : Set (V δ)) (hs : typeLT S = rank δ 3) (t : ℕ) :
    ∃ n > t, ∃ p : Program (encode3 c '' S) 6, W19FixedLengthPrograms.SeedSpec (encode3 c '' S) n shapeB p :=
  fixed_program δ hδ c hi S hs t _ _ properB

end W19ThreeOuterExtraction
