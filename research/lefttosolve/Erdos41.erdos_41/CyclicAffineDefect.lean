module
prelude
public import Init
public import Lean.Elab.Tactic.Omega
@[expose] public section

namespace Erdos41.CyclicAffineDefect

def Controlled (f : Nat → Int) (T : Nat) (E : Int) : Prop :=
  ∀ x y, x+y≤T → -E≤f x+f y-f (x+y) ∧ f x+f y-f (x+y)≤E

private theorem finite_min (f : Nat → Int) (n : Nat) :
    ∃ i≤n, ∀ j≤n, f i≤f j := by
  induction n with
  | zero => exact ⟨0,by omega,by intro j hj; have hz : j=0 := by omega; simpa only [hz] using Int.le_refl (f 0)⟩
  | succ n ih =>
    rcases ih with ⟨i,hi,h⟩
    rcases Int.le_total (f i) (f (n+1)) with hle|hle
    · refine ⟨i,by omega,?_⟩
      intro j hj
      rcases Nat.lt_or_ge j (n+1) with hl|hl
      · exact h j (by omega)
      · have he : j=n+1 := by omega
        simpa only [he] using hle
    · refine ⟨n+1,by omega,?_⟩
      intro j hj
      rcases Nat.lt_or_ge j (n+1) with hl|hl
      · exact Int.le_trans hle (h j (by omega))
      · have he : j=n+1 := by omega
        simpa only [he] using Int.le_refl (f (n+1))

private theorem cyclic_lower (f : Nat → Int) (T : Nat) (E : Int)
    (hE : 0≤E) (hc : Controlled f T E) (hend : f T=0)
    (t : Nat) (ht : t≤T) : -(2*E)≤f t := by
  rcases Nat.lt_or_ge t T with hlt|hlt
  · rcases finite_min f (T-1) with ⟨y,hy,hm⟩
    rcases Nat.lt_or_ge (t+y) T with hn|hw
    · have h := (hc t y (by omega)).1
      have m := hm (t+y) (by omega)
      omega
    · let u := T-y
      let v := t+y-T
      have h1 : u+v=t := by dsimp [u,v]; omega
      have h2 : u+y=T := by dsimp [u]; omega
      have a := (hc u v (by omega)).2
      have b := (hc u y (by omega)).1
      have m := hm v (by dsimp [v]; omega)
      rw [h1] at a
      rw [h2,hend] at b
      omega
  · have he : t=T := by omega
    rw [he,hend]
    omega

theorem cyclic_bound (f : Nat → Int) (T : Nat) (E : Int)
    (hE : 0≤E) (hc : Controlled f T E) (hend : f T=0)
    (t : Nat) (ht : t≤T) : -(2*E)≤f t ∧ f t≤2*E := by
  refine ⟨cyclic_lower f T E hE hc hend t ht,?_⟩
  have hh : Controlled (fun x => -f x) T E := by
    intro x y hxy
    obtain ⟨lo,hi⟩ := hc x y hxy
    change -E≤ -f x + -f y - -f (x+y) ∧ -f x + -f y - -f (x+y)≤E
    omega
  have h := cyclic_lower (fun x => -f x) T E hE hh (by simp [hend]) t ht
  change -(2*E)≤ -f t at h
  omega

theorem affine_bound (f : Nat → Int) (T : Nat) (E : Int)
    (hE : 0≤E) (hc : Controlled f T E) (t : Nat) (ht : t≤T) :
    -(2*((T:Int)*E))≤(T:Int)*f t-(t:Int)*f T ∧
    (T:Int)*f t-(t:Int)*f T≤2*((T:Int)*E) := by
  let g : Nat → Int := fun x => (T:Int)*f x-(x:Int)*f T
  have hT : (0:Int)≤T := by omega
  have hscale : Controlled g T ((T:Int)*E) := by
    intro x y hxy
    obtain ⟨lo,hi⟩ := hc x y hxy
    have eq : g x+g y-g (x+y)=(T:Int)*(f x+f y-f (x+y)) := by
      unfold g
      rw [Int.natCast_add,Int.add_mul,Int.mul_sub,Int.mul_add]
      omega
    rw [eq]
    have a := Int.mul_le_mul_of_nonneg_left lo hT
    have b := Int.mul_le_mul_of_nonneg_left hi hT
    rw [Int.mul_neg] at a
    exact ⟨a,b⟩
  exact cyclic_bound g T ((T:Int)*E) (Int.mul_nonneg hT hE) hscale (by simp [g]) t ht

end Erdos41.CyclicAffineDefect

#print axioms Erdos41.CyclicAffineDefect.cyclic_bound
#print axioms Erdos41.CyclicAffineDefect.affine_bound
