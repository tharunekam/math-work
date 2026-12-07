prelude
import PeriodicPatch

namespace Rule30FirstArrival
open Rule30PairSeparation (RuleLaw light_cone)

theorem empty_cone (x : Nat → Int → Bool) (law : RuleLaw x) (a k : Nat) (z : Int)
    (clear : ∀ w : Int, z-(k:Int)≤w → w≤z+(k:Int) → x a w=false) :
    x (a+k) z=false :=
  light_cone x (fun _ _=>false) law (fun _ _=>rfl) a (z-(k:Int)) (z+(k:Int)) clear
    k z (by omega) (by omega)

/-- A single black cell at the leftmost point of the past light cone reaches its tip. -/
theorem left_corner (x : Nat → Int → Bool) (law : RuleLaw x) (a d : Nat) (z : Int)
    (hit : x a (z-(d:Int))=true)
    (clear : ∀ w : Int, z-(d:Int)<w → w≤z+(d:Int) → x a w=false) :
    x (a+d) z=true := by
  induction d generalizing z with
  | zero => simpa using hit
  | succ d ih =>
    rw [Nat.add_succ,law,
      ih (z-1) (by simpa only [show z-1-(d:Int)=z-((d+1:Nat):Int) by omega] using hit)
        (fun w lo hi=>clear w (by omega) (by omega)),
      empty_cone x law a d z (fun w lo hi=>clear w (by omega) (by omega)),
      empty_cone x law a d (z+1) (fun w lo hi=>clear w (by omega) (by omega))]
    rfl

theorem right_corner (x : Nat → Int → Bool) (law : RuleLaw x) (a d : Nat) (z : Int)
    (hit : x a (z+(d:Int))=true)
    (clear : ∀ w : Int, z-(d:Int)≤w → w<z+(d:Int) → x a w=false) :
    x (a+d) z=true := by
  induction d generalizing z with
  | zero => simpa using hit
  | succ d ih =>
    rw [Nat.add_succ,law,
      empty_cone x law a d (z-1) (fun w lo hi=>clear w (by omega) (by omega)),
      empty_cone x law a d z (fun w lo hi=>clear w (by omega) (by omega)),
      ih (z+1) (by simpa only [show z+1+(d:Int)=z+((d+1:Nat):Int) by omega] using hit)
        (fun w lo hi=>clear w (by omega) (by omega))]
    rfl

/-- Within one initial white gap, every first arrival is exactly h sites from
one endpoint or is the unique midpoint. The tied case makes no assertion
about which time the black site first appears. -/
theorem gap_trichotomy (x : Nat → Int → Bool) (law : RuleLaw x) (a h n m : Nat) (z : Int)
    (left : x a (z-(n:Int))=true) (right : x a (z+(m:Int))=true)
    (clear : ∀w : Int,z-(n:Int)<w → w<z+(m:Int) → x a w=false)
    (past : ∀k<h,x (a+k) z=false) (now : x (a+h) z=true) :
    n=m ∨ (n=h ∧ n<m) ∨ (m=h ∧ m<n) := by
  by_cases tie : n=m
  · exact Or.inl tie
  have lower (k : Nat) (leftK : k<n) (rightK : k<m) : x (a+k) z=false :=
    empty_cone x law a k z (fun w lo hi=>clear w (by omega) (by omega))
  by_cases lt : n<m
  · have front := left_corner x law a n z left (fun w lo hi=>clear w lo (by omega))
    have ge : h≤n := by
      by_cases bad : n<h
      · exact False.elim (Bool.noConfusion (front.symm.trans (past n bad)))
      · omega
    have le : n≤h := by
      by_cases bad : h<n
      · exact False.elim (Bool.noConfusion (now.symm.trans (lower h bad (by omega))))
      · omega
    exact Or.inr (Or.inl ⟨by omega,lt⟩)
  · have front := right_corner x law a m z right (fun w lo hi=>clear w (by omega) hi)
    have ge : h≤m := by
      by_cases bad : m<h
      · exact False.elim (Bool.noConfusion (front.symm.trans (past m bad)))
      · omega
    have le : m≤h := by
      by_cases bad : h<m
      · exact False.elim (Bool.noConfusion (now.symm.trans (lower h (by omega) bad)))
      · omega
    exact Or.inr (Or.inr ⟨by omega,by omega⟩)

end Rule30FirstArrival
#print axioms Rule30FirstArrival.empty_cone
#print axioms Rule30FirstArrival.left_corner
#print axioms Rule30FirstArrival.right_corner
#print axioms Rule30FirstArrival.gap_trichotomy
