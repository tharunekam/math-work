import PencilRankBudget

namespace PinnedPencils.Linear
open Finset Filter Asymptotics
open scoped Classical
open OMA.S_erdos_132 (rareDistances)

/-- Explicit coefficient controlling site count from the spectral and rare counts. -/
def rarityCoefficient (r : ℕ) := 12*(4*(r+2)+1)*(r+3)

theorem coefficient_mono : Monotone rarityCoefficient := by
  intro r s le
  exact Nat.mul_le_mul (Nat.mul_le_mul_left 12 (Nat.add_le_add_right
    (Nat.mul_le_mul_left 4 (Nat.add_le_add_right le 2)) 1)) (Nat.add_le_add_right le 3)

/-- All finite planar configurations of size at least three. -/
theorem spectrum_rare_product (A : Finset Plane) (size : 3≤A.card) :
    A.card≤1+rarityCoefficient (rareDistances A).card*((lengths A).card+1) := by
  classical
  obtain ⟨D,_,⟨a,ha,b,hb,ab⟩,bound⟩ :=
    OMA.R_erdos_132_R3_H2_R1.diameter_witness (A:=A) (by omega)
  let T := insert 0 (lengths A)
  have pal (z : Plane) (hz:z∈A) : dist a z∈T ∨ dist b z∈T := by
    apply Or.inl
    by_cases az : a=z
    · subst z
      simp [T]
    · exact mem_insert_of_mem (length_mem ha hz az)
  have la (z : Plane) (hz:z∈A) : dist b z≤dist a b := (bound b hb z hz).trans_eq ab.symm
  have lb (z : Plane) (hz:z∈A) : dist a z≤dist b a :=
    (bound a ha z hz).trans_eq ((dist_comm b a).trans ab).symm
  have h := three_rank_budget size la lb pal
  have upper : T.card ≤ (lengths A).card+1 := card_insert_le _ _
  calc
    _ ≤ _ := h
    _ = 1+rarityCoefficient (rareDistances A).card*T.card := by unfold rarityCoefficient; ring
    _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_left _ upper) 1

/-- Discrete filter formulation, applicable to arbitrary families of finite sets. -/
theorem rare_tendsto_of_sublinear_discrete {X : Type*} (l : Filter X) (A : X→Finset Plane)
    (sparse : ∀C : ℕ,∀ᶠ i in l,C*((lengths (A i)).card+1)<(A i).card) :
    Tendsto (fun i => (rareDistances (A i)).card) l atTop := by
  apply tendsto_atTop.mpr
  intro r
  let C := rarityCoefficient r+3
  filter_upwards [sparse C] with i hi
  by_contra! below
  have units : 1≤(lengths (A i)).card+1 := by omega
  have cpos : 3≤C := by dsimp [C]; omega
  have min := Nat.mul_le_mul_left C units
  have size : 3≤(A i).card := by simp only [Nat.mul_one] at min; omega
  have product := spectrum_rare_product (A i) size
  have coef := coefficient_mono below.le
  have bound := Nat.mul_le_mul_right ((lengths (A i)).card+1) coef
  have diff : C*((lengths (A i)).card+1)=
      rarityCoefficient r*((lengths (A i)).card+1)+3*((lengths (A i)).card+1) := by
    dsimp only [C]
    ring
  omega

/-- If site counts diverge and the number of distinct distances is little-o of
site count, then the canonical number of rare distances diverges. -/
theorem rare_tendsto_of_sublinear {X : Type*} (l : Filter X) (A : X→Finset Plane)
    (growth : Tendsto (fun i=>(A i).card) l atTop)
    (sparse : (fun i=>((lengths (A i)).card:ℝ)) =o[l] (fun i=>((A i).card:ℝ))) :
    Tendsto (fun i => (rareDistances (A i)).card) l atTop := by
  apply rare_tendsto_of_sublinear_discrete l A
  intro C
  let B := C+1
  have posB : (0:ℝ)<2*(B:ℝ) := by dsimp [B]; positivity
  have eps : (0:ℝ)<1/(2*(B:ℝ)) := div_pos zero_lt_one posB
  filter_upwards [isLittleO_iff.mp sparse eps,tendsto_atTop.mp growth (2*B)] with i hi ni
  have hr : ((lengths (A i)).card:ℝ)≤(1/(2*(B:ℝ)))*((A i).card:ℝ) := by
    simpa only [Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg _)] using hi
  have cancel : (2*(B:ℝ))*((1/(2*(B:ℝ)))*((A i).card:ℝ))=(A i).card := by
    field_simp [posB.ne']
  have upper : (2*(B:ℝ))*((lengths (A i)).card:ℝ)≤(A i).card :=
    (mul_le_mul_of_nonneg_left hr posB.le).trans_eq cancel
  have estimate : (2*B)*(lengths (A i)).card≤(A i).card := by exact_mod_cast upper
  have total : 2*(B*((lengths (A i)).card+1))=(2*B)*(lengths (A i)).card+2*B := by ring
  have delta : B*((lengths (A i)).card+1)=C*((lengths (A i)).card+1)+((lengths (A i)).card+1) := by
    dsimp only [B]
    ring
  omega

end PinnedPencils.Linear
#print axioms PinnedPencils.Linear.spectrum_rare_product
#print axioms PinnedPencils.Linear.rare_tendsto_of_sublinear
