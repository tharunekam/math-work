import FormalConjectures.ErdosProblems.«66»

/-! Classify ordered summands on the first interval above a frozen prefix. -/

open AdditiveCombinatorics Finset

namespace Erdos66Certificates

/-- New coordinates contributing to row `n` when all memberships below `H` are frozen. -/
noncomputable def crossingIndices (A : Set ℕ) (H n : ℕ) : Finset ℕ := by
  classical
  exact (range (n + 1)).filter fun i => H ≤ i ∧ i ∈ A ∧ n - i ∈ A

/-- Below row `2 * H`, two new coordinates cannot occur in the same representation.
Each contributing new coordinate therefore adds exactly two ordered representations. -/
theorem sumRep_dyadic_split (A : Set ℕ) (H n : ℕ) (hn : n < 2 * H) :
    sumRep A n = sumRep (A ∩ Set.Iio H) n + 2 * (crossingIndices A H n).card := by
  classical
  let pairs (B : Set ℕ) := (Finset.HasAntidiagonal.antidiagonal n).filter
    fun p => p.1 ∈ B ∧ p.2 ∈ B
  let old := A ∩ Set.Iio H
  let X := crossingIndices A H n
  let L := X.image fun i => (n-i, i)
  let R := X.image fun i => (i, n-i)
  have hcard (B : Set ℕ) : sumRep B n = (pairs B).card := by
    simp only [sumRep_def, pairs]
  have hpair (B : Set ℕ) (a b : ℕ) :
      (a,b) ∈ pairs B ↔ a + b = n ∧ a ∈ B ∧ b ∈ B := by
    simp only [pairs, Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal]
  have hx (i : ℕ) : i ∈ X ↔ i ≤ n ∧ H ≤ i ∧ i ∈ A ∧ n-i ∈ A := by
    simp only [X, crossingIndices, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff]
  have hL (a b : ℕ) : (a,b) ∈ L ↔ a + b = n ∧ H ≤ b ∧ a ∈ A ∧ b ∈ A := by
    constructor
    · intro h
      obtain ⟨i, hi, hp⟩ := Finset.mem_image.mp h
      obtain ⟨hin, hHi, hiA, hi'A⟩ := (hx i).mp hi
      have hb : i = b := congrArg Prod.snd hp
      have ha : n-i = a := congrArg Prod.fst hp
      subst b
      subst a
      exact ⟨by omega, hHi, hi'A, hiA⟩
    · rintro ⟨hab, hHb, ha, hb⟩
      have he : n-b = a := by omega
      exact Finset.mem_image.mpr ⟨b, (hx b).mpr ⟨by omega, hHb, hb, he.symm ▸ ha⟩,
        Prod.ext he rfl⟩
  have hR (a b : ℕ) : (a,b) ∈ R ↔ (b,a) ∈ L := by
    constructor <;> intro h
    · obtain ⟨i, hi, hp⟩ := Finset.mem_image.mp h
      exact Finset.mem_image.mpr ⟨i, hi, congrArg Prod.swap hp⟩
    · obtain ⟨i, hi, hp⟩ := Finset.mem_image.mp h
      exact Finset.mem_image.mpr ⟨i, hi, congrArg Prod.swap hp⟩
  have split : pairs A = pairs old ∪ (L ∪ R) := by
    ext ⟨a,b⟩
    rw [Finset.mem_union, Finset.mem_union, hpair A, hpair old, hL, hR, hL]
    change (a+b = n ∧ a ∈ A ∧ b ∈ A) ↔
      (a+b = n ∧ (a ∈ A ∧ a < H) ∧ (b ∈ A ∧ b < H)) ∨
      (a+b = n ∧ H ≤ b ∧ a ∈ A ∧ b ∈ A) ∨
      (b+a = n ∧ H ≤ a ∧ b ∈ A ∧ a ∈ A)
    constructor
    · rintro ⟨hs, ha, hb⟩
      by_cases h₁ : a < H
      · by_cases h₂ : b < H
        · exact Or.inl ⟨hs, ⟨ha,h₁⟩, hb,h₂⟩
        · exact Or.inr (Or.inl ⟨hs, by omega, ha, hb⟩)
      · exact Or.inr (Or.inr ⟨by omega, by omega, hb, ha⟩)
    · rintro (⟨hs, ⟨ha,_⟩, hb,_⟩ | ⟨hs,_,ha,hb⟩ | ⟨hs,_,hb,ha⟩)
      · exact ⟨hs,ha,hb⟩
      · exact ⟨hs,ha,hb⟩
      · exact ⟨by omega,ha,hb⟩
  have hLR : Disjoint L R := Finset.disjoint_left.mpr fun ⟨a,b⟩ hl hr => by
    obtain ⟨hs,hb,_,_⟩ := (hL a b).mp hl
    have ha := ((hL b a).mp ((hR a b).mp hr)).2.1
    omega
  have hOC : Disjoint (pairs old) (L ∪ R) := Finset.disjoint_left.mpr fun ⟨a,b⟩ ho hc => by
    obtain ⟨_,ha,hb⟩ := (hpair old a b).mp ho
    rcases Finset.mem_union.mp hc with hl | hr
    · exact (Nat.not_le_of_lt hb.2) ((hL a b).mp hl).2.1
    · exact (Nat.not_le_of_lt ha.2) ((hL b a).mp ((hR a b).mp hr)).2.1
  have lcard : L.card = X.card :=
    Finset.card_image_of_injective _ fun _ _ hp => congrArg Prod.snd hp
  have rcard : R.card = X.card :=
    Finset.card_image_of_injective _ fun _ _ hp => congrArg Prod.fst hp
  change sumRep A n = sumRep old n + 2 * X.card
  rw [hcard, hcard, split, Finset.card_union_of_disjoint hOC, Finset.card_union_of_disjoint hLR,
    lcard, rcard]
  omega

/-- In the solver's offset convention, the new bit at `H+j` is counted in
row `H+s` exactly when its frozen partner at `s-j` is present. -/
noncomputable def offsetHits (A : Set ℕ) (H s : ℕ) : Finset ℕ := by
  classical
  exact (range (s+1)).filter fun j => H+j ∈ A ∧ s-j ∈ A

theorem sumRep_dyadic_offset (A : Set ℕ) (H s : ℕ) (hs : s < H) :
    sumRep A (H+s) = sumRep (A ∩ Set.Iio H) (H+s) + 2 * (offsetHits A H s).card := by
  classical
  have hshift : crossingIndices A H (H+s) = (offsetHits A H s).image (H + ·) := by
    ext i
    simp only [crossingIndices, Finset.mem_filter, Finset.mem_range, Finset.mem_image, offsetHits]
    constructor
    · rintro ⟨hi, hHi, hiA, hp⟩
      have hidx : H+(i-H) = i := by omega
      have hpar : s-(i-H) = H+s-i := by omega
      exact ⟨i-H, ⟨by omega, hidx.symm ▸ hiA, hpar.symm ▸ hp⟩, hidx⟩
    · rintro ⟨j, ⟨hj,hjA,hp⟩, rfl⟩
      have hpar : H+s-(H+j) = s-j := by omega
      exact ⟨by omega, by omega, hjA, hpar.symm ▸ hp⟩
  rw [sumRep_dyadic_split A H (H+s) (by omega), hshift]
  rw [Finset.card_image_of_injective _ (by intro i j h; exact Nat.add_left_cancel h)]

end Erdos66Certificates

#print axioms Erdos66Certificates.sumRep_dyadic_split
#print axioms Erdos66Certificates.sumRep_dyadic_offset
