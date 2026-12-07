import ArcCommonSupport
import PencilShallowExposure

namespace PinnedPencils.ArcIncidence
open Finset
open scoped Classical
open OMA.S_erdos_132 (rareDistances pairMultiplicity)
open PinnedPencils.Linear (pinnedFrequent shallow_two_row_support)

/-- For every vertex exposed by deleting t other sites there is an explicit
linear error in t with linear dependence on the number of globally rare lengths. -/
theorem shallow_vertex (A Q : Finset Plane) (sub : Q⊆A) (o : Plane) (ho : o∈Q)
    (vertex : o∉convexHull ℝ (↑(Q.erase o) : Set Plane)) :
    A.card≤2+2*((rareDistances A).card+1)^2 ∨
    A.card+2≤(8*(rareDistances A).card+12)*((A\Q).card+1)+
      (8*(rareDistances A).card+13)*((rareDistances A).card+2)*
        ((rareDistances A).card+(pinnedFrequent A o).card+1) := by
  classical
  let R := (rareDistances A).card
  let K := R+2
  let C := 8*R+12
  let M := R+(pinnedFrequent A o).card+1
  let W := insert o (A\Q)
  have wA : W⊆A := insert_subset (sub ho) sdiff_subset
  have wc : W.card≤(A\Q).card+1 := card_insert_le _ _
  by_cases enough : K≤(lengths A).card
  · by_cases size : 3≤Q.card
    · right
      obtain ⟨d,e,dh,eh,ne,dp,ep,B,ba,bc,inside⟩ := shallow_two_row_support A Q sub o size
        (Erdos132.RobustPencilIncidence.exposed_of_peel_vertex Q ho vertex) enough
      have main := common_support A B W ba wA K (by dsimp [K]; omega) ne dh eh dp ep inside
      have c₁ : 8*K-4=C := by dsimp [K,C]; omega
      have c₂ : 8*K-3=C+1 := by dsimp [K,C]; omega
      rw [c₁,c₂] at main
      have b : B.card≤M*(2*K) := bc
      have lift := Nat.mul_le_mul_left (C+1) b
      have del := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left C wc)
      have upper := main.trans (Nat.add_le_add del lift)
      have factor : 2*(C*((A\Q).card+1))+(C+1)*(M*(2*K))=
          2*(C*((A\Q).card+1)+(C+1)*K*M) := by ring
      rw [factor] at upper
      change A.card+2≤C*((A\Q).card+1)+(8*R+13)*K*M
      have add : 8*R+13=C+1 := by dsimp [C]; omega
      rw [add]
      omega
    · right
      have rem := card_sdiff_of_subset sub
      have big : 4≤C := by dsimp [C]; omega
      have times := Nat.mul_le_mul_right ((A\Q).card+1) big
      change A.card+2≤C*((A\Q).card+1)+_
      omega
  · left
    by_cases large : 2≤A.card
    · have h := OMA.R_erdos_132_R2.card_sub_two_le_two_mul_sq A large
      change A.card-2≤2*(lengths A).card^2 at h
      have bound : (lengths A).card≤R+1 := by dsimp [K] at enough; omega
      have h₂ : (lengths A).card^2≤(R+1)^2 := by
        simpa only [pow_two] using Nat.mul_le_mul bound bound
      change A.card≤2+2*(R+1)^2
      omega
    · omega

end PinnedPencils.ArcIncidence
#print axioms PinnedPencils.ArcIncidence.shallow_vertex
