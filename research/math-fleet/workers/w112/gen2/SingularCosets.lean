import Mathlib

/-! Singular-ridge excess bounds the number of cosets of liftable binary
cycles. The additive argument only uses the pairing b ↦ o−b. -/
namespace W112.SingularCosets

variable {A ι : Type*}

section Group
variable [AddCommGroup A]

/-- If every nonliftable word has weight at least a, and complementary
weights total less than 2a, every word is liftable or belongs to one fixed
nontrivial coset. Every liftable word has weight at most S−a. -/
theorem two_cosets (L : AddSubgroup A) (o : A) (w : A → ℕ) (a S : ℕ)
    (nontrivial : ∃ x, x ∉ L) (lower : ∀ x, x ∉ L → a ≤ w x)
    (paired : ∀ x, w x + w (o-x) ≤ S) (small : S < 2*a) :
    o ∉ L ∧ (∀ x, x ∈ L ↔ o-x ∉ L) ∧ (∀ x, x ∉ L → o-x ∈ L) ∧
      ∀ x, x ∈ L → w x ≤ S-a := by
  have one (x : A) (hx : x ∉ L) : o-x ∈ L := by
    by_contra h
    have ha := lower x hx
    have hb := lower (o-x) h
    have ht := paired x
    omega
  have out : o ∉ L := by
    obtain ⟨x,hx⟩ := nontrivial
    intro ho
    exact hx (by simpa using L.sub_mem ho (one x hx))
  have opp (x : A) (hx : x ∈ L) : o-x ∉ L := by
    intro h
    exact out (by simpa using L.add_mem h hx)
  refine ⟨out,fun x => ⟨opp x,fun h => by by_contra hx;exact h (one x hx)⟩,one,?_⟩
  intro x hx
  have ha := lower (o-x) (opp x hx)
  have ht := paired x
  omega

/-- The two alternatives give the actual index two in the quotient. -/
theorem quotient_card_two (L : AddSubgroup A) (o : A)
    (ho : o ∉ L) (pair : ∀ x, x ∉ L → o-x ∈ L) : Nat.card (A ⧸ L) = 2 := by
  classical
  let z : A ⧸ L := 0
  let p : A ⧸ L := QuotientAddGroup.mk o
  have ne : p ≠ z := by
    change (QuotientAddGroup.mk o : A ⧸ L) ≠ 0
    exact fun h => ho ((QuotientAddGroup.eq_zero_iff o).mp h)
  let e : Bool → A ⧸ L := fun b => if b then p else z
  have onto : Function.Surjective e := by
    intro y
    obtain ⟨x,rfl⟩ := QuotientAddGroup.mk_surjective y
    by_cases hx : x ∈ L
    · exact ⟨false,by simpa [e,z] using ((QuotientAddGroup.eq_zero_iff x).mpr hx).symm⟩
    · have h : (QuotientAddGroup.mk (o-x) : A ⧸ L)=0 :=
        (QuotientAddGroup.eq_zero_iff (o-x)).mpr (pair x hx)
      have heq : (QuotientAddGroup.mk o : A ⧸ L)=QuotientAddGroup.mk x := by
        apply sub_eq_zero.mp
        exact h
      exact ⟨true,by simpa [e,p] using heq⟩
  have inj : Function.Injective e := by
    intro x y h
    cases x <;> cases y <;> simp_all [e]
  exact (Nat.card_congr (Equiv.ofBijective e ⟨inj,onto⟩)).symm.trans (by simp [Nat.card_eq_fintype_card])
end Group

variable [DecidableEq ι]

def xor (O B : Finset ι) : Finset ι := (O \ B) ∪ (B \ O)

/-- The paired Hamming weights count the odd rows once and exterior
coordinates of the second support twice. -/
theorem paired_cardinality (O B : Finset ι) :
    B.card+(xor O B).card=O.card+2*(B \ O).card := by
  have dis : Disjoint (O \ B) (B \ O) := Finset.disjoint_left.mpr (by
    intro x hx hy;exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_sdiff.mp hy).1)
  have h₁ := Finset.card_sdiff_add_card_inter O B
  have h₂ := Finset.card_sdiff_add_card_inter B O
  rw [Finset.inter_comm B O] at h₂
  rw [xor,Finset.card_union_of_disjoint dis]
  omega

/-- The odd rows cost at least one unit of excess and the even rows at
least two since every singular row has physical valence at least three. -/
theorem physical_budget (J : Finset ι) (d : ι → ℕ) (degree : ∀ i∈J, 3≤d i)
    (B : Finset ι) (sub : B ⊆ J) :
    B.card + (xor (J.filter (fun i => Odd (d i))) B).card ≤ ∑ i ∈ J, (d i-2) := by
  classical
  let O := J.filter (fun i => Odd (d i))
  change B.card+(xor O B).card ≤ _
  rw [paired_cardinality]
  have hj : O ⊆ J := Finset.filter_subset _ _
  have h₁ : O.card ≤ ∑ i ∈ O, (d i-2) := by
    have h := Finset.sum_le_sum (s:=O) (f:=fun _ => (1:ℕ)) (g:=fun i => d i-2)
      (fun i hi => by have h := degree i (hj hi);omega)
    simpa using h
  have h₂ : 2*(J \ O).card ≤ ∑ i ∈ J \ O, (d i-2) := by
    have h := Finset.sum_le_sum (s:=J \ O) (f:=fun _ => (2:ℕ)) (g:=fun i => d i-2) (by
      intro i hi
      obtain ⟨mem,off⟩ := Finset.mem_sdiff.mp hi
      have low := degree i mem
      have neq : d i ≠ 3 := by
        intro eq
        apply off
        exact Finset.mem_filter.mpr ⟨mem,by rw [eq];decide⟩
      omega)
    simpa [Nat.mul_comm] using h
  have mono : B \ O ⊆ J \ O := fun _ hx => Finset.mem_sdiff.mpr
    ⟨sub (Finset.mem_sdiff.mp hx).1,(Finset.mem_sdiff.mp hx).2⟩
  have le := Finset.card_le_card mono
  have split := Finset.sum_sdiff (f:=fun i => d i-2) hj
  omega

/-- An actual support realization of a cycle group inherits the index and
weight bound directly from the odd physical incidence rows. -/
theorem physical_index_two [AddCommGroup A] (L : AddSubgroup A) (o : A)
    (support : A → Finset ι) (J : Finset ι) (d : ι → ℕ) (a : ℕ)
    (degree : ∀ i ∈ J, 3≤d i) (inside : ∀ x, support x ⊆ J)
    (opposite : ∀ x, support (o-x) = xor (J.filter (fun i => Odd (d i))) (support x))
    (nontrivial : ∃ x, x ∉ L) (lower : ∀ x, x ∉ L → a ≤ (support x).card)
    (small : (∑ i ∈ J, (d i-2)) < 2*a) :
    Nat.card (A ⧸ L)=2 ∧ ∀ x, x∈L → (support x).card ≤ (∑ i∈J,(d i-2))-a := by
  have out := two_cosets L o (fun x => (support x).card) a (∑ i∈J,(d i-2))
    nontrivial lower (fun x => by rw [opposite];exact physical_budget J d degree _ (inside x)) small
  exact ⟨quotient_card_two L o out.1 out.2.2.1,out.2.2.2⟩

end W112.SingularCosets
