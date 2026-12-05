import W96SidonUnion
import W96FiniteDeletion
import Mathlib.Data.Nat.ModEq

/-! The least positive integral slope for deletion-free affine Sidon extensions. -/

namespace W96AffineSlope

open Set W96FiniteDeletion

def aff (q c x : ℕ) : ℕ := q*x+c

/-- The same affine map works for every Sidon source, including finite sources. -/
def Universal (F : Finset ℕ) (q c : ℕ) : Prop :=
  ∀ S : Set ℕ, IsSidon S → IsSidon ((F : Set ℕ) ∪ (aff q c '' S))

private theorem image_sidon {q c : ℕ} (hq : 0 < q) {S : Set ℕ} (hS : IsSidon S) :
    IsSidon (aff q c '' S) := by
  rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩ _ ⟨u,hu,rfl⟩ _ ⟨v,hv,rfl⟩ eqn
  have scaled : q*(a+u) = q*(b+v) := by
    dsimp only [aff] at eqn
    simp only [Nat.mul_add]
    omega
  rcases hS a ha b hb u hu v hv (Nat.eq_of_mul_eq_mul_left hq scaled) with
    ⟨e₁,e₂⟩ | ⟨e₁,e₂⟩
  · exact Or.inl ⟨congrArg _ e₁,congrArg _ e₂⟩
  · exact Or.inr ⟨congrArg _ e₁,congrArg _ e₂⟩

private theorem two_sidon (d : ℕ) : IsSidon {x : ℕ | x = 0 ∨ x = d} := by
  rintro a (rfl | rfl) b (rfl | rfl) u (rfl | rfl) v (rfl | rfl) he <;> omega

/-- If c is above twice the old maximum, the only obstructions are repeated
old residues and an old mark sharing the offset residue. Each obstruction
already appears on some two-mark source containing zero. -/
theorem universal_iff (F : Finset ℕ) {B q c : ℕ} (hF : IsSidon (F : Set ℕ))
    (bound : ∀ f ∈ F, f ≤ B) (hq : 0 < q) (hc : 2*B < c) :
    Universal F q c ↔
      (∀ d ∈ positiveGaps F, ¬q ∣ d) ∧ (∀ f ∈ F, ¬Nat.ModEq q f c) := by
  constructor
  · intro good
    have obstruct (a b : ℕ) (ha : a ∈ F) (hab : a < b)
        (hb : b ∈ F ∨ b = c) (div : q ∣ b-a) : False := by
      obtain ⟨d,hd⟩ := div
      let U : Set ℕ := {x | x = 0 ∨ x = d}
      let A := (F : Set ℕ) ∪ aff q c '' U
      have hA : IsSidon A := good U (two_sidon d)
      have offset : c ∈ A := Or.inr ⟨0,Or.inl rfl,by simp [aff]⟩
      have newMark : aff q c d ∈ A := Or.inr ⟨d,Or.inr rfl,rfl⟩
      have hbA : b ∈ A := hb.elim Or.inl (fun e => e.symm ▸ offset)
      have eqn : a+aff q c d = b+c := by dsimp only [aff]; omega
      have small := bound a ha
      rcases hA a (Or.inl ha) b hbA (aff q c d) newMark c offset eqn with h | h <;> omega
    constructor
    · intro d hd dv
      obtain ⟨a,ha,b,hb,hab,rfl⟩ := mem_positiveGaps.mp hd
      exact obstruct a b ha hab (Or.inl hb) dv
    · intro f hf eqn
      have hfB := bound f hf
      have hfc : f < c := by omega
      exact obstruct f c hf hfc (Or.inr rfl) ((Nat.modEq_iff_dvd' hfc.le).mp eqn)
  · rintro ⟨gaps,free⟩ S hS
    let T := aff q c '' S
    have hT : IsSidon T := image_sidon hq hS
    have loc (x : ℕ) (hx : x ∈ T) : c ≤ x := by
      obtain ⟨u,_,rfl⟩ := hx
      dsimp only [aff]
      omega
    have res (x : ℕ) (hx : x ∈ T) : Nat.ModEq q x c := by
      obtain ⟨u,_,rfl⟩ := hx
      exact Nat.ModEq.modulus_mul_add
    have prior (a : ℕ) (ha : a ∈ F) (ht : a ∈ T) : False := by
      have h := bound a ha
      have hc' := loc a ht
      omega
    have mixedOld (f : ℕ) (_hf : f ∈ F) (x : ℕ) (hx : x ∈ T)
        (a : ℕ) (ha : a ∈ F) (b : ℕ) (hb : b ∈ F) : f+x ≠ a+b := by
      have ht := loc x hx
      have ha' := bound a ha
      have hb' := bound b hb
      omega
    have mixedNew (f : ℕ) (hf : f ∈ F) (x : ℕ) (hx : x ∈ T)
        (y : ℕ) (hy : y ∈ T) (z : ℕ) (hz : z ∈ T) (eqn : f+x = y+z) : False := by
      have both : Nat.ModEq q (f+x) (c+c) := eqn.symm ▸ (res y hy).add (res z hz)
      exact free f hf ((res x hx).add_right_cancel both)
    apply (W96SidonUnion.sidon_union_iff hF hT prior mixedOld mixedNew).mpr
    constructor
    · intro a ha b hb x hx y hy hab hxy eqn
      have he : a+y = b+x := by omega
      have hcng : Nat.ModEq q (a+y) (b+x) := by
        change (a+y)%q = (b+x)%q
        rw [he]
      have hfb := ((res y hy).trans (res x hx).symm).add_right_cancel hcng
      exact gaps (b-a) (mem_positiveGaps.mpr ⟨a,ha,b,hb,hab,rfl⟩)
        ((Nat.modEq_iff_dvd' hab.le).mp hfb)
    · intro a ha b hb x hx y hy
      have ht := loc x hx
      have ha' := bound a ha
      have hb' := bound b hb
      omega

/-- A slope is admissible if an offset exists that works for every Sidon set. -/
def Admissible (F : Finset ℕ) (B q : ℕ) : Prop :=
  0 < q ∧ ∃ c, 2*B < c ∧ Universal F q c

def Eligible (F : Finset ℕ) (q : ℕ) : Prop :=
  F.card < q ∧ ∀ d ∈ positiveGaps F, ¬q ∣ d

private theorem residue_image_card {F : Finset ℕ} {q : ℕ}
    (gaps : ∀ d ∈ positiveGaps F, ¬q ∣ d) : (F.image (·%q)).card = F.card := by
  apply Finset.card_image_of_injOn
  intro a ha b hb eqn
  have neq (u v : ℕ) (hu : u ∈ F) (hv : v ∈ F) (hlt : u < v)
      (same : Nat.ModEq q u v) : False :=
    gaps (v-u) (mem_positiveGaps.mpr ⟨u,hu,v,hv,hlt,rfl⟩) ((Nat.modEq_iff_dvd' hlt.le).mp same)
  rcases lt_trichotomy a b with h | h | h
  · exact (neq a b ha hb h eqn).elim
  · exact h
  · exact (neq b a hb ha h eqn.symm).elim

/-- A positive integral slope admits an offset precisely when the old residues
are all distinct and at least one of the q residues remains vacant. -/
theorem admissible_iff (F : Finset ℕ) {B q : ℕ} (hF : IsSidon (F : Set ℕ))
    (bound : ∀ f ∈ F, f ≤ B) : Admissible F B q ↔ Eligible F q := by
  let V := F.image (·%q)
  constructor
  · rintro ⟨hq,c,hc,good⟩
    obtain ⟨gaps,free⟩ := (universal_iff F hF bound hq hc).mp good
    have size : V.card = F.card := residue_image_card gaps
    have vacant : c%q ∉ V := by
      rintro h
      obtain ⟨f,hf,he⟩ := Finset.mem_image.mp h
      exact free f hf he
    have sub : insert (c%q) V ⊆ Finset.range q := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hv
      · exact Finset.mem_range.mpr (Nat.mod_lt _ hq)
      · obtain ⟨f,_,rfl⟩ := Finset.mem_image.mp hv
        exact Finset.mem_range.mpr (Nat.mod_lt _ hq)
    have limit := Finset.card_le_card sub
    rw [Finset.card_insert_of_notMem vacant,Finset.card_range,size] at limit
    exact ⟨by omega,gaps⟩
  · rintro ⟨room,gaps⟩
    have hq : 0 < q := by omega
    have hlt : V.card < (Finset.range q).card := by
      rw [show V.card = F.card from residue_image_card gaps,Finset.card_range]
      exact room
    obtain ⟨r,hr,free⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    let c := q*(2*B+1)+r
    have scale := Nat.mul_le_mul_right (2*B+1) (show 1 ≤ q by omega)
    simp only [one_mul] at scale
    have hc : 2*B < c := by dsimp [c]; omega
    have hmod : c%q = r := by
      change (q*(2*B+1)+r)%q = r
      rw [Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt (Finset.mem_range.mp hr)]
    refine ⟨hq,c,hc,(universal_iff F hF bound hq hc).mpr ⟨gaps,?_⟩⟩
    intro f hf same
    change f%q = c%q at same
    rw [hmod] at same
    exact free (Finset.mem_image.mpr ⟨f,hf,same⟩)

private theorem exists_eligible (F : Finset ℕ) : ∃ q, Eligible F q := by
  refine ⟨F.sup id+F.card+1,by omega,?_⟩
  intro d hd dv
  obtain ⟨a,_,b,hb,hab,he⟩ := mem_positiveGaps.mp hd
  have bound : b ≤ F.sup id := Finset.le_sup (f := id) hb
  have ge := Nat.le_of_dvd (show 0 < d by omega) dv
  omega

/-- The smallest allowable slope is defined entirely by the finite prefix. -/
noncomputable def leastSlope (F : Finset ℕ) : ℕ := by
  classical
  exact Nat.find (exists_eligible F)

theorem leastSlope_spec (F : Finset ℕ) {B : ℕ} (hF : IsSidon (F : Set ℕ))
    (bound : ∀ f ∈ F, f ≤ B) :
    Admissible F B (leastSlope F) ∧ ∀ q, Admissible F B q → leastSlope F ≤ q := by
  classical
  exact ⟨(admissible_iff F hF bound).mpr (Nat.find_spec (exists_eligible F)),
    fun _ h => Nat.find_min' (exists_eligible F) ((admissible_iff F hF bound).mp h)⟩

end W96AffineSlope
