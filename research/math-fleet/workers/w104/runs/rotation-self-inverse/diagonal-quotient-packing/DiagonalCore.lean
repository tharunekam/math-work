import Mathlib

/-! W104/W23 diagonal-fibre decomposition: abstract additive core.
The quotient counting and field realization remain separate. -/
namespace MathFleet.W104.DiagonalPacking

theorem diagonal_iff {F : Type*} [AddCommGroup F] (f : F → F)
    (h2 : ∀ a : F, a+a=0) (x z : F) :
    f x+f z=x+z ↔ x+f x=z+f z := by
  constructor
  · intro h
    calc
      x+f x = (x+f x)+(z+z) := by rw [h2 z,add_zero]
      _ = (x+z)+(f x+z) := by abel
      _ = (f x+f z)+(f x+z) := by rw [← h]
      _ = (f x+f x)+(z+f z) := by abel
      _ = z+f z := by rw [h2 (f x),zero_add]
  · intro h
    calc
      f x+f z = (f x+f z)+(x+x) := by rw [h2 x,add_zero]
      _ = (x+f x)+(x+f z) := by abel
      _ = (z+f z)+(x+f z) := by rw [h]
      _ = (f z+f z)+(x+z) := by abel
      _ = x+z := by rw [h2 (f z),zero_add]

theorem cross_rectangle {F : Type*} [AddCommGroup F] (f : F → F)
    (h2 : ∀ a : F, a+a=0) (x z t : F)
    (hx : f x=x+t) (hxt : f (x+t)=x)
    (hz : f z=z+t) (hzt : f (z+t)=z) :
    f x+f z=x+z ∧
    f (x+t)+f (z+t)=x+z ∧
    f x+f (z+t)=x+z+t ∧
    f (x+t)+f z=x+z+t := by
  refine ⟨?_,?_,?_,?_⟩
  · rw [hx,hz]
    calc
      x+t+(z+t) = (x+z)+(t+t) := by abel
      _ = x+z := by rw [h2 t,add_zero]
  · rw [hxt,hzt]
  · rw [hx,hzt]
    abel
  · rw [hxt,hz]
    abel

theorem six_at_fixed_cross {F : Type*} [AddCommGroup F] (f : F → F)
    (h2 : ∀ a : F, a+a=0) (x z t r : F)
    (hx : f x=x+t) (hxt : f (x+t)=x)
    (hz : f z=z+t) (hzt : f (z+t)=z)
    (hs : x+z=r) (hzero : f 0=0) (hf : f r=r) (hr : r≠0)
    (hpts : ([x,z,x+t,z+t] : List F).Nodup)
    (hnz : (0 : F) ∉ ([x,z,x+t,z+t] : List F))
    (hnr : r ∉ ([x,z,x+t,z+t] : List F)) :
    ([0,r,x,z,x+t,z+t] : List F).Nodup ∧
    0+r=r ∧ x+z=r ∧ (x+t)+(z+t)=r ∧
    f 0+f r=r ∧ f x+f z=r ∧ f (x+t)+f (z+t)=r := by
  obtain ⟨h₁,h₂,_,_⟩ := cross_rectangle f h2 x z t hx hxt hz hzt
  refine ⟨?_,zero_add r,hs,?_,?_,h₁.trans hs,h₂.trans hs⟩
  · apply List.nodup_cons.mpr
    refine ⟨?_,List.nodup_cons.mpr ⟨hnr,hpts⟩⟩
    intro hm
    rcases List.mem_cons.mp hm with h | h
    · exact hr h.symm
    · exact hnz h
  · calc
      (x+t)+(z+t) = (x+z)+(t+t) := by abel
      _ = r := by rw [hs,h2 t,add_zero]
  · rw [hzero,hf,zero_add]

end MathFleet.W104.DiagonalPacking
#print axioms MathFleet.W104.DiagonalPacking.diagonal_iff
#print axioms MathFleet.W104.DiagonalPacking.cross_rectangle
#print axioms MathFleet.W104.DiagonalPacking.six_at_fixed_cross
