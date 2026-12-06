import Mathlib

/-! Restricting a minimizing residue assignment proves monotonicity of the exact
lower certificate obtained by subtracting independent one-row maxima. The
certificate is integer-valued because it can be strictly negative. -/

namespace WheelIndependentCapacity
open Finset

def survivors (I P : Finset ℕ) (a : ℕ → ℕ) : Finset ℕ :=
  I.filter fun n => ∀ p ∈ P, n%p ≠ a p%p

def row (S : Finset ℕ) (q r : ℕ) : Finset ℕ :=
  S.filter fun n => n%q = r%q

noncomputable def stock (I P : Finset ℕ) : ℕ :=
  sInf {n | ∃ a : ℕ → ℕ, (survivors I P a).card = n}

noncomputable def capacity (I P : Finset ℕ) (q : ℕ) : ℕ :=
  sSup {n | ∃ (a : ℕ → ℕ) (r : ℕ), (row (survivors I P a) q r).card = n}

noncomputable def certificate (I P B : Finset ℕ) : ℤ :=
  (stock I P:ℤ) - ((∑ q ∈ B \ P, capacity I P q : ℕ):ℤ)

private theorem survivors_mono (I : Finset ℕ) {P Q : Finset ℕ} (inc : P ⊆ Q)
    (a : ℕ → ℕ) : survivors I Q a ⊆ survivors I P a := by
  intro n hn
  obtain ⟨inside,avoid⟩ := mem_filter.mp hn
  exact mem_filter.mpr ⟨inside,fun p hp => avoid p (inc hp)⟩

private theorem stock_le (I P : Finset ℕ) (a : ℕ → ℕ) :
    stock I P ≤ (survivors I P a).card :=
  Nat.sInf_le (s := {n | ∃ b : ℕ → ℕ, (survivors I P b).card = n}) ⟨a,rfl⟩

private theorem stock_attained (I P : Finset ℕ) :
    ∃ a : ℕ → ℕ, (survivors I P a).card = stock I P :=
  Nat.sInf_mem (s := {n | ∃ b : ℕ → ℕ, (survivors I P b).card = n})
    ⟨_,fun _ => 0,rfl⟩

private theorem row_le (I P : Finset ℕ) (a : ℕ → ℕ) (q r : ℕ) :
    (row (survivors I P a) q r).card ≤ capacity I P q := by
  apply le_csSup (s := {n | ∃ (b : ℕ → ℕ) (s : ℕ), (row (survivors I P b) q s).card = n})
  · refine ⟨I.card,?_⟩
    rintro _ ⟨b,s,rfl⟩
    exact (Finset.card_filter_le _ _).trans (Finset.card_filter_le _ _)
  · exact ⟨a,r,rfl⟩

theorem capacity_antitone (I : Finset ℕ) {P Q : Finset ℕ} (inc : P ⊆ Q) (q : ℕ) :
    capacity I Q q ≤ capacity I P q := by
  apply csSup_le (s := {n | ∃ (a : ℕ → ℕ) (r : ℕ), (row (survivors I Q a) q r).card = n})
    ⟨_,fun _ => 0,0,rfl⟩
  rintro _ ⟨a,r,rfl⟩
  exact (card_le_card (filter_subset_filter _ (survivors_mono I inc a))).trans (row_le I P a q r)

/-- The global minimum at a later cutoff may choose different old phases. A
minimizer restricted to the earlier cutoff suffices for the correct direction. -/
theorem stock_restriction (I P Q : Finset ℕ) :
    stock I P ≤ stock I Q + ∑ q ∈ Q \ P, capacity I P q := by
  classical
  obtain ⟨a,attained⟩ := stock_attained I Q
  let S := survivors I P a
  let T := survivors I Q a
  let R (q : ℕ) := row S q (a q)
  have incl : S ⊆ T ∪ (Q \ P).biUnion R := by
    intro n hn
    obtain ⟨inside,old⟩ := Finset.mem_filter.mp hn
    by_cases safe : ∀ q ∈ Q, n%q ≠ a q%q
    · exact mem_union_left _ (mem_filter.mpr ⟨inside,safe⟩)
    · push_neg at safe
      obtain ⟨q,hq,hit⟩ := safe
      have out : q ∉ P := fun hp => old q hp hit
      exact mem_union_right _ (mem_biUnion.mpr ⟨q,mem_sdiff.mpr ⟨hq,out⟩,mem_filter.mpr ⟨hn,hit⟩⟩)
  have cc : (∑ q ∈ Q \ P, (R q).card) ≤ ∑ q ∈ Q \ P, capacity I P q :=
    sum_le_sum fun q _ => row_le I P a q (a q)
  calc
    _ ≤ S.card := stock_le I P a
    _ ≤ (T ∪ (Q \ P).biUnion R).card := card_le_card incl
    _ ≤ T.card + ((Q \ P).biUnion R).card := card_union_le _ _
    _ ≤ T.card + ∑ q ∈ Q \ P, capacity I P q :=
      Nat.add_le_add_left (Finset.card_biUnion_le.trans cc) _
    _ = _ := by rw [show T.card = stock I Q from attained]

theorem certificate_monotone (I : Finset ℕ) {P Q B : Finset ℕ} (ij : P ⊆ Q)
    (jk : Q ⊆ B) : certificate I P B ≤ certificate I Q B := by
  have dis : Disjoint (Q \ P) (B \ Q) := disjoint_left.mpr
    (fun _ h₁ h₂ => (mem_sdiff.mp h₂).2 (mem_sdiff.mp h₁).1)
  have union : (Q \ P) ∪ (B \ Q) = B \ P := by
    ext p
    simp only [mem_union,mem_sdiff]
    constructor
    · rintro (⟨q,np⟩|⟨b,nq⟩)
      · exact ⟨jk q,np⟩
      · exact ⟨b,fun pp => nq (ij pp)⟩
    · rintro ⟨b,np⟩
      by_cases q : p ∈ Q
      · exact Or.inl ⟨q,np⟩
      · exact Or.inr ⟨b,q⟩
  have small : (∑ q ∈ B \ Q, capacity I Q q) ≤ ∑ q ∈ B \ Q, capacity I P q :=
    sum_le_sum (fun q _ => capacity_antitone I ij q)
  have joint : stock I P + ∑ q ∈ B \ Q, capacity I Q q ≤
      stock I Q + ∑ q ∈ B \ P, capacity I P q := calc
    _ ≤ (stock I Q + ∑ q ∈ Q \ P, capacity I P q) + ∑ q ∈ B \ Q, capacity I P q :=
      Nat.add_le_add (stock_restriction I P Q) small
    _ = _ := by rw [← union, Finset.sum_union dis, Nat.add_assoc]
  dsimp only [certificate]
  omega

/-- Positivity of the certificate is sufficient to leave an actual survivor. -/
theorem certificate_le_stock (I P B : Finset ℕ) : certificate I P B ≤ (stock I B:ℤ) := by
  have h := stock_restriction I P B
  dsimp only [certificate]
  omega

/-- The integer interval and cutoff prime sets in the BFT survivor subtraction. -/
theorem cutoff_certificate_monotone (y : ℕ) {u v w : ℕ} (uv : u ≤ v) (vw : v ≤ w) :
    certificate (Icc 0 y) u.primesLE w.primesLE ≤ certificate (Icc 0 y) v.primesLE w.primesLE := by
  apply certificate_monotone
  · intro p hp
    obtain ⟨le,prime⟩ := Nat.mem_primesLE.mp hp
    exact Nat.mem_primesLE.mpr ⟨le.trans uv,prime⟩
  · intro p hp
    obtain ⟨le,prime⟩ := Nat.mem_primesLE.mp hp
    exact Nat.mem_primesLE.mpr ⟨le.trans vw,prime⟩

#print axioms certificate_le_stock
#print axioms capacity_antitone
#print axioms stock_restriction
#print axioms certificate_monotone
#print axioms cutoff_certificate_monotone
end WheelIndependentCapacity
