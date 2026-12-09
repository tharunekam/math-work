prelude
import Support26407SievePath

/-! Scaling numerator and denominator by the same positive integer
commutes with the entire recursive continuation price. -/
namespace Support26407SievePath
open Support26407ChainStep Force8191Euler

def scale (s : Node) (g : Nat) : Node := {s with num := s.num*g, den := s.den*g}

private theorem next_scale (c : Search) (s : Node) (k g : Nat) :
    next c (scale s g) k = scale (next c s k) g := by
  simp [next,scale,Nat.mul_assoc,Nat.mul_comm]

private theorem eligible_scale (c : Search) (s : Node) (k : Nat) {g : Nat} (hg : 0 < g) :
    eligible c (scale s g) k ↔ eligible c s k := by
  let p := k*s.q-1
  change (p ∉ c.forbidden ∧ (p+1)*(s.num*g) < 2*(s.den*g)*p ∧ _ ∧ _) ↔
    (p ∉ c.forbidden ∧ (p+1)*s.num < 2*s.den*p ∧ _ ∧ _)
  rw [show (p+1)*(s.num*g)=(p+1)*s.num*g by ac_rfl,
      show 2*(s.den*g)*p=2*s.den*p*g by ac_rfl,Nat.mul_lt_mul_right hg]
  rfl

/-- A common positive factor leaves the computed price identical, at every depth. -/
theorem price_scale (c : Search) (d : Nat) (s : Node) {g : Nat} (hg : 0 < g) :
    price c d (scale s g) = price c d s := by
  induction d generalizing s with
  | zero => rfl
  | succ d ih =>
    have same : (fun k => if eligible c (scale s g) k then price c d (next c (scale s g) k) else 0) =
        (fun k => if eligible c s k then price c d (next c s k) else 0) := by
      funext k
      by_cases h : eligible c s k
      · rw [if_pos ((eligible_scale c s k hg).mpr h),if_pos h,next_scale,ih]
      · rw [if_neg (fun h' => h ((eligible_scale c s k hg).mp h')),if_neg h]
    simp only [price]
    rw [same]
    rfl

/-- Node used by the reference search with the chosen Euler fraction. -/
def reduced (c : Search) (rn rd q : Nat) : Node :=
  ⟨q,rn*(q+1),rd*q,anchorMask (q+1) c.anchors⟩

theorem price_reduced (c : Search) (d : Nat) (K : List Nat) (q rn rd g : Nat)
    (hg : 0 < g) (hn : eulerNum K = rn*g) (hd : K.prod = rd*g) :
    price c d (root c K q) = price c d (reduced c rn rd q) := by
  have num : eulerNum (K++[q]) = eulerNum K * (q+1) := by
    simp [eulerNum,List.prod_append]
  have den : (K++[q]).prod = K.prod * q := by simp [List.prod_append]
  have eq : root c K q = scale (reduced c rn rd q) g := by
    simp [root,scale,reduced,num,den,hn,hd,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm]
  rw [eq,price_scale c d _ hg]

#print axioms price_scale
#print axioms price_reduced
end Support26407SievePath
