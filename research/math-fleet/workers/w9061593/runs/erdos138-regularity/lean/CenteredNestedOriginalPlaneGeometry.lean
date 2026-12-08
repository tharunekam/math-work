import CenteredOriginalPlaneRebase
import OriginalVectorPlanarChart

namespace E138Regularity.PhysicalProbeSampling
open Finset E138Regularity.Higher

/-- A marked planar child in the auxiliary prime carries back both
original physical coordinates along one stride. Only the marked sites
need witnesses in the parent. The unwrapped coordinate starts are shared
by all these witnesses and the omitted-axis step fits its parent. -/
theorem centered_nested_original_plane_geometry {p P J K W H w h : ℕ} [NeZero p] [NeZero P]
    (jp : 0<J) (kp : 0<K) (lo : 24*J≤P) (hi : P≤48*J) (wcap : W≤2*J) (hcap : H≤2*J)
    (cw : w≤2*K) (ch : h≤2*K) (o : Fin 2 → ZMod p) (q : ZMod p) (qn : q≠0)
    (initial : 48*(q.val*J)≤p) (a : Fin 2 → ZMod P) (r : ZMod P) (rn : r≠0)
    (drift : 48*(r.val*K)≤P) (S : Finset (Fin w × Fin h)) (pop : S.Nonempty)
    (old : (Fin w × Fin h) → Fin W × Fin H)
    (rep : ∀ z ∈ S, centeredOriginalPlaneIndex (P:=P) J (old z)=
      (![a 0+r*(z.1.val:ZMod P),a 1+r*(z.2.val:ZMod P)] : Fin 2 → ZMod P)) :
    let step := q*(r.val:ZMod p)
    0<r.val ∧ r.val*K≤J ∧ step≠0 ∧ 48*(step.val*K)≤p ∧ ∃ b c : ZMod p, ∀ z ∈ S,
      o 0+(old z).1.val • q=b+z.1.val • step ∧ o 1+(old z).2.val • q=c+z.2.val • step := by
  classical
  intro step
  obtain ⟨seed,hs⟩ := pop
  have vals (z) (hz : z ∈ S) (i : Fin 2) :
      ((![a 0+r*(z.1.val:ZMod P),a 1+r*(z.2.val:ZMod P)] : Fin 2 → ZMod P) i).val =
      2*J+(![(old z).1.val,(old z).2.val] : Fin 2 → ℕ) i := by
    rw [←rep z hz]
    exact centered_original_plane_index_values jp lo wcap hcap (old z) i
  have sx : (a 0+r*(seed.1.val:ZMod P)).val=2*J+(old seed).1.val := vals seed hs 0
  have sy : (a 1+r*(seed.2.val:ZMod P)).val=2*J+(old seed).2.val := vals seed hs 1
  have ox := (old seed).1.isLt
  have oy := (old seed).2.isLt
  obtain ⟨pos,fit,b,_,xb⟩ := unwrap_centered_original_planar_coordinate jp lo hi kp cw (a 0) r rn drift
    seed.1 (by omega) (by omega)
  obtain ⟨_,_,c,_,yc⟩ := unwrap_centered_original_planar_coordinate jp lo hi kp ch (a 1) r rn drift
    seed.2 (by omega) (by omega)
  obtain ⟨nz,_,bounded⟩ := nested_original_physical_step (C:=48) q qn (by decide) pos kp fit initial
  refine ⟨pos,fit,nz,bounded,o 0+q*((b:ZMod p)-(2*J:ℕ)),o 1+q*((c:ZMod p)-(2*J:ℕ)),?_⟩
  intro z hz
  have lx : b+z.1.val*r.val=2*J+(old z).1.val := (xb z.1).2.symm.trans (vals z hz 0)
  have ly : c+z.2.val*r.val=2*J+(old z).2.val := (yc z.2).2.symm.trans (vals z hz 1)
  constructor
  · simpa only [step,nsmul_eq_mul,mul_comm,mul_left_comm,mul_assoc] using
      centered_original_physical_coordinate (o 0) q lx
  · simpa only [step,nsmul_eq_mul,mul_comm,mul_left_comm,mul_assoc] using
      centered_original_physical_coordinate (o 1) q ly

end E138Regularity.PhysicalProbeSampling
