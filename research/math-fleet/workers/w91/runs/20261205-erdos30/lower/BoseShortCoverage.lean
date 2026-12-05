import BoseRelativeDifference
import SingerCyclicLags

/-! Nonmultiples of q+1 occur as directed differences in the actual
q-mark Bose ruler in the quadratic field's cyclic group. -/

namespace W91.BoseShortCoverage

open W38.BoseChowlaField W38.BoseRelativeDifference W91.SingerCyclicLags

def covers {M : ℕ} (S : Finset (ZMod M)) (q : ℕ) : Prop :=
  ∀ d : ℕ, ¬(q+1)∣d → ∃ x∈S, ∃ y∈S, x-y=(d:ZMod M)

/-- A base subgroup element has exponent divisible by its cyclic index. -/
theorem index_dvd_of_base {U G : Type*} [AddCommGroup U] [AddCommGroup G] [Fintype U]
    {M : ℕ} (k s : ℕ) (hk : 0<k) (hM : k*s=M) (hU : Fintype.card U=k)
    (e : ZMod M ≃+ G) (f : U →+ G) (u : U) (d : ℕ) (he : e (d:ZMod M)=f u) : s∣d := by
  have hz : k • e (d:ZMod M)=0 := by
    rw [he,← map_nsmul,← hU,card_nsmul_eq_zero,map_zero]
  have hr : k • (d:ZMod M)=0 := e.injective (by simpa only [map_nsmul,map_zero] using hz)
  have hc : ((k*d:ℕ):ZMod M)=0 := by simpa only [Nat.cast_mul,nsmul_eq_mul] using hr
  have hd := (ZMod.natCast_eq_zero_iff (k*d) M).mp hc
  rw [← hM] at hd
  exact Nat.dvd_of_mul_dvd_mul_left hk hd

theorem predecessor_product (q : ℕ) : (q-1)*(q+1)=q^2-1 := by
  cases q with
  | zero => rfl
  | succ n =>
    simp only [Nat.succ_sub_one]
    ring_nf
    omega

theorem shifted_ruler_fixed {F E : Type*} [Field F] [Field E] [Algebra F E] [Fintype F] [Fintype E]
    {M : ℕ} (hq : 2<Fintype.card F) (hsize : Fintype.card E=(Fintype.card F)^2)
    (hM : M=(Fintype.card F)^2-1) (e : ZMod M ≃+ Additive Eˣ)
    (θ : E) (hθ : θ ∉ Set.range (algebraMap F E)) :
    let S := Finset.univ.image (fun x : F => e.symm (shifted θ hθ x))
    IsSidon (S : Set (ZMod M)) ∧ S.card=Fintype.card F ∧ covers S (Fintype.card F) := by
  classical
  let S := Finset.univ.image (fun x : F => e.symm (shifted θ hθ x))
  refine ⟨?_,?_,?_⟩
  · intro x hx y hy z hz w hw he
    have hmem {g : ZMod M} (hg : g∈S) : e g ∈ Set.range (shifted θ hθ) := by
      obtain ⟨a,_,ha⟩ := Finset.mem_image.mp hg
      exact ⟨a,by rw [← ha,e.apply_symm_apply]⟩
    have hsum : e x+e z=e y+e w := by simpa only [map_add] using congrArg e he
    rcases shifted_range_sidon θ hθ _ (hmem hx) _ (hmem hy) _ (hmem hz) _ (hmem hw) hsum with h | h
    · exact Or.inl ⟨e.injective h.1,e.injective h.2⟩
    · exact Or.inr ⟨e.injective h.1,e.injective h.2⟩
  · exact (Finset.card_image_of_injective Finset.univ
      (e.symm.injective.comp (shifted_injective θ hθ))).trans Finset.card_univ
  · intro d hd
    have hU : Fintype.card (Additive Fˣ)=Fintype.card F-1 := by rw [Fintype.card_additive,Fintype.card_units]
    have himg : e (d:ZMod M) ∉ Finset.univ.image (baseUnits F E) := by
      intro h
      obtain ⟨u,_,hu⟩ := Finset.mem_image.mp h
      exact hd (index_dvd_of_base (Fintype.card F-1) (Fintype.card F+1) (by omega)
        ((predecessor_product _).trans hM.symm) hU e (baseUnits F E) u d hu.symm)
    have hab : e (d:ZMod M) ∈ (Finset.univ : Finset F).offDiag.image (difference θ hθ) := by
      rw [offDiag_image_eq_compl hsize θ hθ]
      exact Finset.mem_compl.mpr himg
    obtain ⟨⟨x,y⟩,_,hxy⟩ := Finset.mem_image.mp hab
    refine ⟨e.symm (shifted θ hθ x),Finset.mem_image.mpr ⟨x,Finset.mem_univ _,rfl⟩,
      e.symm (shifted θ hθ y),Finset.mem_image.mpr ⟨y,Finset.mem_univ _,rfl⟩,?_⟩
    apply e.injective
    rw [map_sub,e.apply_symm_apply,e.apply_symm_apply]
    exact hxy

theorem shifted_ruler {F E : Type*} [Field F] [Field E] [Algebra F E] [Fintype F] [Fintype E]
    {M : ℕ} (hq : 2<Fintype.card F) (hsize : Fintype.card E=(Fintype.card F)^2)
    (hM : M=(Fintype.card F)^2-1) (e : ZMod M ≃+ Additive Eˣ)
    (θ : E) (hθ : θ ∉ Set.range (algebraMap F E)) :
    ∃ S : Finset (ZMod M), IsSidon (S : Set (ZMod M)) ∧ S.card=Fintype.card F ∧ covers S (Fintype.card F) := by
  exact ⟨Finset.univ.image (fun x : F => e.symm (shifted θ hθ x)),shifted_ruler_fixed hq hsize hM e θ hθ⟩

/-- A cyclic equivalence and a non-base element in the same quadratic field. -/
theorem quadratic_parameters {F E : Type*} [Field F] [Field E] [Algebra F E] [Fintype F] [Fintype E]
    {M : ℕ} (hq' : 2<Fintype.card F) (hsiz : Fintype.card E=(Fintype.card F)^2)
    (hM : M=(Fintype.card F)^2-1) :
    ∃ _ : ZMod M ≃+ Additive Eˣ, ∃ θ : E, θ∉Set.range (algebraMap F E) := by
  classical
  have hlt : Fintype.card F < Fintype.card E := by
    rw [hsiz,pow_two]
    simpa only [Nat.mul_one] using Nat.mul_lt_mul_of_pos_left (show 1<Fintype.card F by omega) (Fintype.card_pos)
  obtain ⟨θ,hθ⟩ : ∃ θ : E, θ∉Set.range (algebraMap F E) := by
    by_contra! h
    exact (not_le_of_gt hlt) (Fintype.card_le_of_surjective _ h)
  have horder : Nat.card (Additive Eˣ)=M := by
    rw [Nat.card_eq_fintype_card,Fintype.card_additive,Fintype.card_units,hsiz,hM]
  have e : ZMod M ≃+ Additive Eˣ := by
    rw [← horder]
    exact zmodAddCyclicAddEquiv (G := Additive Eˣ) inferInstance
  exact ⟨e,θ,hθ⟩

theorem finite_field_ruler (F : Type*) [Field F] [Finite F] (p M : ℕ)
    [Fact p.Prime] [CharP F p] [NeZero M] (hq : 2<Nat.card F) (hM : M=(Nat.card F)^2-1) :
    ∃ S : Finset (ZMod M), IsSidon (S : Set (ZMod M)) ∧ S.card=Nat.card F ∧ covers S (Nat.card F) := by
  classical
  let E := FiniteField.Extension F p 2
  let : Fintype F := Fintype.ofFinite F
  let : Fintype E := Fintype.ofFinite E
  have hE : Nat.card E = (Nat.card F)^2 := FiniteField.natCard_extension F p 2
  have hsiz : Fintype.card E=(Fintype.card F)^2 := by simpa only [← Nat.card_eq_fintype_card] using hE
  have hq' : 2<Fintype.card F := by simpa only [← Nat.card_eq_fintype_card] using hq
  have hM' : M=(Fintype.card F)^2-1 := by simpa only [← Nat.card_eq_fintype_card] using hM
  obtain ⟨e,θ,hθ⟩ := quadratic_parameters (F := F) (E := E) hq' hsiz hM'
  simpa only [Nat.card_eq_fintype_card] using shifted_ruler hq' hsiz hM' e θ hθ

theorem prime_power_ruler (p e M : ℕ) [NeZero M]
    (hp : p.Prime) (he : e≠0) (hq : 2<p^e) (hM : M=(p^e)^2-1) :
    ∃ S : Finset (ZMod M), IsSidon (S : Set (ZMod M)) ∧ S.card=p^e ∧ covers S (p^e) := by
  let : Fact p.Prime := ⟨hp⟩
  have hcard := GaloisField.card p e he
  have hq' : 2<Nat.card (GaloisField p e) := by simpa only [hcard] using hq
  have hM' : M=(Nat.card (GaloisField p e))^2-1 := by simpa only [hcard] using hM
  simpa only [hcard] using finite_field_ruler (GaloisField p e) p M hq' hM'

theorem ordered_rep {q M : ℕ} {S : Finset (ZMod M)} {p : ZMod q → ZMod M}
    (hr : Set.range p=(S : Set (ZMod M))) (hc : covers S q) :
    ∀ d, 0<d → d≤q/2 → ∃ i b : ZMod q, p (b+1)=p i+(d:ZMod M) := by
  intro d hd hbound
  have hnd : ¬(q+1)∣d := fun he => (not_le_of_gt (by omega : d<q+1)) (Nat.le_of_dvd hd he)
  obtain ⟨x,hx,y,hy,hxy⟩ := hc d hnd
  obtain ⟨j,hj⟩ : x∈Set.range p := by rwa [hr]
  obtain ⟨i,hi⟩ : y∈Set.range p := by rwa [hr]
  refine ⟨i,j-1,?_⟩
  rw [sub_add_cancel,hj,hi]
  exact (sub_eq_iff_eq_add.mp hxy).trans (add_comm _ _)

end W91.BoseShortCoverage
