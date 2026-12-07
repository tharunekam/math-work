import FourNineTerminalGeometry

namespace Erdos132.MarkedTerminalGeometry
open EuclideanGeometry Erdos132.FourNineTerminals Erdos132.FourNineTerminalGeometry

structure Chart where
  a : Fin 9
  b : Fin 9
  x : Fin 9
  y : Fin 9
  z : Fin 9
  first : Nat
  second : Nat

def tag (w : Nat) (i j : Fin 9) : Nat :=
  if i<j then colour w (slot i.val j.val) else colour w (slot j.val i.val)

def valid (w : Nat) (q : Chart) : Prop :=
  (q.a≠q.b ∧ q.a≠q.x ∧ q.a≠q.y ∧ q.a≠q.z ∧
   q.b≠q.x ∧ q.b≠q.y ∧ q.b≠q.z ∧ q.x≠q.y ∧ q.x≠q.z ∧ q.y≠q.z) ∧
  tag w q.a q.x=q.first ∧ tag w q.a q.y=q.first ∧ tag w q.a q.z=q.first ∧
  tag w q.b q.x=q.second ∧ tag w q.b q.y=q.second ∧ tag w q.b q.z=q.second

instance (w : Nat) (q : Chart) : Decidable (valid w q) := by unfold valid; infer_instance

theorem impossible (w : Nat) (q : Chart) (proof : valid w q) : ¬Realizes w := by
  rintro ⟨f,r,inj,hm⟩
  obtain ⟨⟨nab,nax,nay,naz,nbx,nby,nbz,nxy,nxz,nyz⟩,ax,ay,az,bx,byy,bz⟩ := proof
  have applies (i j : Fin 9) (ne : i≠j) : dist (f i) (f j)=r (tag w i j) := by
    by_cases ord : i<j
    · simpa only [tag,if_pos ord] using hm i j ord
    · have rev : j<i := lt_of_le_of_ne (le_of_not_gt ord) ne.symm
      simpa only [tag,if_neg ord,dist_comm (f i) (f j)] using hm j i rev
  let C : Sphere Plane := ⟨f q.a,r q.first⟩
  let D : Sphere Plane := ⟨f q.b,r q.second⟩
  have ab : C≠D := by
    intro eq
    have same := congrArg Sphere.center eq
    exact nab (inj same)
  have cx : f q.x∈C := mem_sphere'.mpr ((applies q.a q.x nax).trans (congrArg r ax))
  have cy : f q.y∈C := mem_sphere'.mpr ((applies q.a q.y nay).trans (congrArg r ay))
  have cz : f q.z∈C := mem_sphere'.mpr ((applies q.a q.z naz).trans (congrArg r az))
  have dx : f q.x∈D := mem_sphere'.mpr ((applies q.b q.x nbx).trans (congrArg r bx))
  have dy : f q.y∈D := mem_sphere'.mpr ((applies q.b q.y nby).trans (congrArg r byy))
  have dz : f q.z∈D := mem_sphere'.mpr ((applies q.b q.z nbz).trans (congrArg r bz))
  rcases eq_of_mem_sphere_of_mem_sphere_of_finrank_eq_two
    (by simp [Plane] : Module.finrank ℝ Plane=2) ab (inj.ne nxy)
    cx cy cz dx dy dz with eq | eq
  · exact nxz (inj eq).symm
  · exact nyz (inj eq).symm

end Erdos132.MarkedTerminalGeometry
#print axioms Erdos132.MarkedTerminalGeometry.impossible
