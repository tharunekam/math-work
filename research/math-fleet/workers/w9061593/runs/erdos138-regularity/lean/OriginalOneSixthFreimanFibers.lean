import PrimeDenseQuadAffine

namespace E138Regularity.Higher
open Finset Classical
open scoped Pointwise

/-- Cauchy–Davenport applied twice on the original fiber gives an
explicit bound for the actual four-term difference domain. -/
theorem original_quad_domain_card_lower {p : ℕ} [Fact p.Prime] (S : Finset (ZMod p)) (present : S.Nonempty) :
    min p (4*S.card-3)≤(quadDomain S).card := by
  classical
  let A := S+S
  obtain ⟨z,hz⟩ := present
  have ap : A.Nonempty := ⟨z+z,Finset.mem_add.mpr ⟨z,hz,z,hz,rfl⟩⟩
  have neg : (-A).Nonempty := by
    obtain ⟨a,ha⟩ := ap
    exact ⟨-a,by simpa using ha⟩
  have one : min p (S.card+S.card-1)≤A.card := ZMod.cauchy_davenport (Fact.out : p.Prime) present present
  have two := ZMod.cauchy_davenport (Fact.out : p.Prime) ap neg
  rw [Finset.card_neg] at two
  have includes : A+(-A)⊆quadDomain S := by
    intro t mem
    obtain ⟨a,ha,u,hu,rfl⟩ := Finset.mem_add.mp mem
    obtain ⟨x,hx,y,hy,eq₁⟩ := Finset.mem_add.mp ha
    have negU : -u∈A := by simpa using hu
    obtain ⟨z,hz,w,hw,eq₂⟩ := Finset.mem_add.mp negU
    let q : FiberQuad (S : Set (ZMod p)) := ⟨⟨x,hx⟩,⟨y,hy⟩,⟨z,hz⟩,⟨w,hw⟩⟩
    have value : q.input=a+u := calc
      _ = (x+y)-(z+w) := by dsimp only [q,FiberQuad.input]; abel
      _ = a-(-u) := by rw [eq₁,eq₂]
      _ = _ := by simp
    exact Finset.mem_filter.mpr ⟨mem_univ _,q,value⟩
  have bound := Finset.card_le_card includes
  have positive := Finset.card_pos.mpr present
  have modulus := (Fact.out : p.Prime).one_lt
  omega

/-- The actual sixth-order Freiman law on a single prime fiber already
forces a global scalar affine formula on that fiber once its cardinal
passes the explicit one-sixth threshold (including integer endpoints). -/
theorem original_six_freiman_affine_of_card {p : ℕ} [Fact p.Prime] (S : Finset (ZMod p))
    (f : ZMod p → ZMod p) (law : IsAddFreimanHom 6 (S : Set (ZMod p)) Set.univ f)
    (dense : 2*p+10<12*S.card) : ∃ a b : ZMod p, ∀ x∈S, f x=a*x+b := by
  have nonempty : S.Nonempty := Finset.card_pos.mp (by omega)
  apply scalar_affine_of_large_quad_domain S nonempty f law
  have lower := original_quad_domain_card_lower S nonempty
  have modulus := (Fact.out : p.Prime).one_lt
  omega

end E138Regularity.Higher
