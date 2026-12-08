import RegisteredLiftedPlanarPairMarks
import NestedOriginalPhysicalStep

open Finset E138Regularity.Higher

namespace E138Regularity.PhysicalProbeSampling

/-- Lift the true paired model back through the original physical
parent without changing its coefficient list. Its positive product
stride is the ordinary refinement times the actual original step.
The registered final drift uses the original step representative. -/
theorem registered_original_planar_physical_lift {p W H K B J w h d : ℕ} [Fact p.Prime]
    (A : Finset (Fin 2 → ZMod p)) (ξ : (Fin 2 → ZMod p) → ZMod p)
    (base : Fin 2 → ZMod p) (q : ZMod p) (qn : q≠0)
    (dp : 0<d) (kp : 0<K) (width : B≤K) (oldRoom : d*K≤W) (drift : 48*(q.val*W)≤p)
    (wl : K≤w) (wh : w<2*K) (hl : K≤h) (hh : h<2*K)
    (S : Finset (Fin W × Fin H)) (marks : Finset (Fin w × Fin h)) (x₀ y₀ : ℕ)
    {δ : ℝ} (nonnegative : 0≤δ) (mass : δ*((w*h:ℕ):ℝ)≤marks.card)
    (jp : 0<J) (a b c e : Fin J → ZMod p) :
    let parent := fun t : Fin W × Fin H =>
      (![base 0+q*(t.1.val:ZMod p),base 1+q*(t.2.val:ZMod p)] : Fin 2 → ZMod p)
    (∀ t ∈ S, parent t ∈ A) →
    (∀ z ∈ marks, ∃ t ∈ S, t.1.val=x₀+z.1.val*d ∧ t.2.val=y₀+z.2.val*d ∧ ∃ i,
      ξ (parent t)=a i+(z.1.val:ZMod p)*b i+(t.2.val:ZMod p)*c i+
        ((z.1.val:ZMod p)*(t.2.val:ZMod p))*e i) →
    ∃ C : OriginalChartCertificate p 2 B A ξ (δ/(2:ℝ)^2), C.cellCount=1 ∧ C.alternatives=J := by
  classical
  intro parent genuine reconstruct
  let step := q*(d:ZMod p)
  let origin : Fin 2 → ZMod p := ![base 0+q*(x₀:ZMod p),base 1+q*(y₀:ZMod p)]
  obtain ⟨nz,_,span⟩ := nested_original_physical_step (C:=48) q qn (by decide) dp kp oldRoom drift
  have delta : 8*(3*(2*K))*step.val≤p := by
    change 48*(step.val*K)≤p at span
    calc
      _ = 48*(step.val*K) := by ring
      _ ≤ _ := span
  have stepPos : 0<step.val := Nat.pos_of_ne_zero (fun z => nz (by
    rw [←ZMod.natCast_zmod_val step,z,Nat.cast_zero]))
  have large : 3*(2*K)≤p := by
    have widthBound : K≤step.val*K :=
      (by simpa only [Nat.one_mul] using Nat.mul_le_mul_right K (show 1≤step.val from stepPos))
    change 48*(step.val*K)≤p at span
    omega
  let child := fun z : Fin w × Fin h =>
    (![origin 0+step*(z.1.val:ZMod p),origin 1+step*(z.2.val:ZMod p)] : Fin 2 → ZMod p)
  have coordinate (z : Fin w × Fin h) (t : Fin W × Fin H)
      (sx : t.1.val=x₀+z.1.val*d) (sy : t.2.val=y₀+z.2.val*d) : child z=parent t := by
    funext j
    apply (Fin.forall_fin_two.mpr ?_) j
    constructor
    · change (base 0+q*(x₀:ZMod p))+(q*(d:ZMod p))*(z.1.val:ZMod p)=base 0+q*(t.1.val:ZMod p)
      rw [sx,Nat.cast_add,Nat.cast_mul]
      ring
    · change (base 1+q*(y₀:ZMod p))+(q*(d:ZMod p))*(z.2.val:ZMod p)=base 1+q*(t.2.val:ZMod p)
      rw [sy,Nat.cast_add,Nat.cast_mul]
      ring
  apply registered_lifted_planar_pair_marks A ξ origin step nz kp width large delta
    wl wh.le hl hh.le marks nonnegative mass jp a b c e (y₀:ZMod p) (d:ZMod p)
  · intro z hz
    obtain ⟨t,ht,sx,sy,_⟩ := reconstruct z hz
    exact (coordinate z t sx sy).symm ▸ genuine t ht
  · intro z hz
    obtain ⟨t,_,sx,sy,i,agrees⟩ := reconstruct z hz
    refine ⟨i,?_⟩
    change ξ (child z)=_
    rw [coordinate z t sx sy,agrees,sy,Nat.cast_add,Nat.cast_mul]
    ring

end E138Regularity.PhysicalProbeSampling
