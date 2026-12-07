import PencilLinear

namespace PinnedPencils.Linear
open Finset
open scoped Classical
open OMA.S_erdos_132 (rareDistances pairMultiplicity)

noncomputable def frequentLong (A : Finset Plane) (D : ℝ) : Finset ℝ :=
  (lengths A).filter fun d => D/2<d ∧ A.card<pairMultiplicity A d

/-- Every configuration has many rare distances, many frequent lengths above
half the diameter, or both. No pencil assumption appears in the statement. -/
theorem rare_or_frequent_long (A : Finset Plane) (a b : Plane)
    (ha : a∈A) (hb : b∈A) (size : 3≤A.card)
    (diam : ∀p∈A,∀q∈A,dist p q≤dist a b) :
    A.card≤20*((rareDistances A).card+(frequentLong A (dist a b)).card+1)^3 := by
  classical
  let D := dist a b
  let H := frequentLong A D
  let R := (rareDistances A).card
  let M := R+H.card+1
  let T := insert (D/2) (rareDistances A ∪ H)
  let k := T.card
  have positive : 0<k := card_pos.mpr ⟨D/2,mem_insert_self _ _⟩
  have kM : k≤M := by
    have x := card_insert_le (D/2) (rareDistances A ∪ H)
    have y := card_union_le (rareDistances A) H
    change (insert (D/2) (rareDistances A ∪ H)).card ≤ (rareDistances A).card+H.card+1
    omega
  have RM : R+1≤M := by dsimp [M]; omega
  have posM : 1≤M := by omega
  have inT (u v : Plane) (hu : u∈A) (hv : v∈A) (long : D/2 ≤ dist u v) :
      dist u v∈T := by
    rcases eq_or_lt_of_le long with eq|lt
    · exact mem_insert.mpr (Or.inl eq.symm)
    · have ld : 0≤D := dist_nonneg
      have pos : 0<dist u v := by linarith
      have label := length_mem hu hv (dist_pos.mp pos)
      apply mem_insert_of_mem
      by_cases freq : A.card < pairMultiplicity A (dist u v)
      · exact mem_union_right _ (mem_filter.mpr ⟨label,lt,freq⟩)
      · exact mem_union_left _ (mem_filter.mpr ⟨label,
          OMA.R_erdos_132_R3_H2_R1.positive_mult label,le_of_not_gt freq⟩)
  have cover (z : Plane) (hz : z∈A) : dist a z∈T ∨ dist b z∈T := by
    by_cases h : D/2 ≤ dist a z
    · exact Or.inl (inT a z ha hz h)
    · apply Or.inr (inT b z hb hz ?_)
      have tri := dist_triangle a z b
      rw [dist_comm z b] at tri
      change dist a b / 2 ≤ dist b z
      change ¬(dist a b / 2 ≤ dist a z) at h
      linarith
  change A.card≤20*M^3
  by_contra! room
  let K := R+k+1
  have KM : K≤2*M := by dsimp only [K]; omega
  have mm : M ≤ M^2 := by
    simpa only [sq,Nat.mul_one] using Nat.mul_le_mul_left M posM
  have mmm : M^2 ≤ M^3 := by
    calc
      M^2 = M^2*1 := by simp
      _ ≤ M^2*M := Nat.mul_le_mul_left _ posM
      _ = _ := by ring
  have spec : (4*k)*K ≤ 8*M^2 := by
    calc
      _ ≤ (4*M)*(2*M) := Nat.mul_le_mul (Nat.mul_le_mul_left 4 kM) KM
      _ = _ := by ring
  have threshold : 4*k+8*k^2*K ≤ 20*M^3 := by
    calc
      _ ≤ 4*M+8*M^2*(2*M) := Nat.add_le_add (Nat.mul_le_mul_left 4 kM)
        (Nat.mul_le_mul (Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left kM 2)) KM)
      _ = 4*M+16*M^3 := by ring
      _ ≤ _ := by omega
  have la (z : Plane) (hz:z∈A) : dist b z≤dist a b := diam b hb z hz
  have lb (z : Plane) (hz:z∈A) : dist a z≤dist b a := (diam a ha z hz).trans_eq (dist_comm a b)
  have budget := rare_budget (K:=K) size positive la lb cover
    (show (4*k)*K≤A.card-1 by omega) (threshold.trans room.le)
  change R+k+1-k≤R at budget
  omega

end PinnedPencils.Linear
#print axioms PinnedPencils.Linear.rare_or_frequent_long
