import EmptyArcSpacing
import BoseShortCoverage

/-! All nonmultiples and a long adjacent gap on the same quadratic Bose ruler. -/

namespace W91.BoseCoveredSpacing

open W38.BoseChowlaField W38.BoseRelativeDifference W38.BoseEmptyWindow
open W91.BoseShortCoverage W91.SingerCyclicLags

variable {F E : Type*} [Field F] [Field E] [Algebra F E] [Fintype F] [Fintype E]
variable {M : ℕ} [NeZero M]

/-- Apply W38's cyclic coset and grid avoidance lemmas before existentially
hiding the image of the shifted field line. -/
theorem window_on_image (hq : 2<Fintype.card F) (hsize : Fintype.card E=(Fintype.card F)^2)
    (hM : M=(Fintype.card F)^2-1) (e : ZMod M ≃+ Additive Eˣ)
    (θ : E) (hθ : θ ∉ Set.range (algebraMap F E)) :
    let S := Finset.univ.image (fun x : F => e.symm (shifted θ hθ x))
    ∃ t : ZMod M, ∀ i : ℕ, i<2*(Fintype.card F-1) → t+(i:ZMod M)∉S := by
  classical
  let q := Fintype.card F
  have hq' : 2<q := hq
  let a (i : ℕ) := ((Additive.toMul (e (i:ZMod M)) : Eˣ) : E)
  have hU : Fintype.card (Additive Fˣ)=q-1 := by rw [Fintype.card_additive,Fintype.card_units]
  have hG : Fintype.card (Additive Eˣ)=M := by rw [Fintype.card_additive,Fintype.card_units,hsize,hM]
  have hf : (q-1)*(q+1)=M := (predecessor_product q).trans hM.symm
  have hdir (c : E) : ∃ i<2*(q-1), c*a i ∈ Set.range (algebraMap F E) := by
    by_cases hc : c=0
    · refine ⟨0,by omega,0,?_⟩
      rw [hc,zero_mul,map_zero]
    · let C := Additive.ofMul (Units.mk0 c hc)
      obtain ⟨i,hi,u,hu⟩ := cyclic_coset_cover (q-1) (q+1) (by omega) hf hU hG e
        (baseUnits F E) baseUnits_injective C
      have he := congrArg (fun z : Additive Eˣ => ((Additive.toMul z : Eˣ) : E)) hu
      change a i*c=algebraMap F E ((Additive.toMul u : Fˣ) : F) at he
      exact ⟨i,by omega,(Additive.toMul u : Fˣ),by rw [mul_comm]; exact he.symm⟩
  obtain ⟨c,hc,havoid⟩ := avoiding_shifted_line hsize θ hθ a (2*(q-1)) (by rfl) hdir
  let t := e.symm (Additive.ofMul (Units.mk0 c hc))
  refine ⟨t,?_⟩
  intro i hi hmem
  obtain ⟨x,_,hx⟩ := Finset.mem_image.mp hmem
  apply havoid i hi
  refine ⟨x,?_⟩
  have he : shifted θ hθ x=Additive.ofMul (Units.mk0 c hc)+e (i:ZMod M) := by
    simpa only [t,e.apply_symm_apply,map_add] using congrArg e hx
  exact congrArg (fun z : Additive Eˣ => ((Additive.toMul z : Eˣ) : E)) he

/-- This conclusion is about the prescribed finite image, for every cyclic
equivalence and every non-base element, including their common ordered labeling. -/
theorem fixed_ruler (hq : 2<Fintype.card F) (hsize : Fintype.card E=(Fintype.card F)^2)
    (hM : M=(Fintype.card F)^2-1) (e : ZMod M ≃+ Additive Eˣ)
    (θ : E) (hθ : θ ∉ Set.range (algebraMap F E)) :
    let q := Fintype.card F
    let S := Finset.univ.image (fun x : F => e.symm (shifted θ hθ x))
    IsSidon (S : Set (ZMod M)) ∧ S.card=q ∧ covers S q ∧
      ∃ p : ZMod q → ZMod M, ordered p ∧ Set.range p=(S : Set (ZMod M)) ∧
        ∃ i, 2*(q-1)<distance p i 1 := by
  letI : NeZero (Fintype.card F) := ⟨by omega⟩
  let S := Finset.univ.image (fun x : F => e.symm (shifted θ hθ x))
  obtain ⟨hS,hc,hr⟩ := shifted_ruler_fixed hq hsize hM e θ hθ
  obtain ⟨t,ht⟩ := window_on_image hq hsize hM e θ hθ
  obtain ⟨p,hp,hpS⟩ := exists_ordered_labels S hc
  exact ⟨hS,hc,hr,p,hp,hpS,W91.EmptyArcSpacing.gap_of_empty hp (by omega) t
    (fun u hu => by rw [hpS]; exact ht u hu)⟩

/-- At every prime-power order q>2 there is one q-mark ruler that represents
every nonmultiple of q+1 and has a gap of at least 2q−1. -/
theorem prime_power_gap {q : ℕ} (hprime : IsPrimePow q) (hq : 2<q) :
    ∃ S : Finset (ZMod (q^2-1)), IsSidon (S : Set (ZMod (q^2-1))) ∧ S.card=q ∧ covers S q ∧
      ∃ p : ZMod q → ZMod (q^2-1), ordered p ∧ Set.range p=(S : Set (ZMod (q^2-1))) ∧
        ∃ i, 2*(q-1)<distance p i 1 := by
  classical
  obtain ⟨p,n,hp,hn,heq⟩ := (isPrimePow_nat_iff q).mp hprime
  letI : Fact p.Prime := ⟨hp⟩
  let K := GaloisField p n
  let L := FiniteField.Extension K p 2
  letI : Fintype K := Fintype.ofFinite K
  letI : Fintype L := Fintype.ofFinite L
  have hK : Fintype.card K=q := by
    rw [← Nat.card_eq_fintype_card]
    exact (GaloisField.card p n hn.ne').trans heq
  have hL : Fintype.card L=(Fintype.card K)^2 := by
    simpa only [← Nat.card_eq_fintype_card] using FiniteField.natCard_extension K p 2
  have hM : q^2-1=(Fintype.card K)^2-1 := by rw [hK]
  have hsq : 1<q^2 := by
    nlinarith only [Nat.mul_le_mul (show 2≤q by omega) (show 2≤q by omega)]
  letI : NeZero (q^2-1) := ⟨by omega⟩
  have hq' : 2<Fintype.card K := by rwa [hK]
  obtain ⟨e,θ,hθ⟩ := quadratic_parameters (F := K) (E := L) hq' hL hM
  refine ⟨Finset.univ.image (fun x : K => e.symm (shifted θ hθ x)),?_⟩
  simpa only [hK] using fixed_ruler hq' hL hM e θ hθ

end W91.BoseCoveredSpacing
