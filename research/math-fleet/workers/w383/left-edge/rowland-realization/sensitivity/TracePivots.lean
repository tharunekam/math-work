prelude
import Init.Data.Int.Lemmas
import Init.Omega

namespace Rule30TracePivot

abbrev Row := Int → Bool

/-- Rule 30 in moving coordinates. Physical position at time t is j−t. -/
def moving (x : Row) : Nat → Row
  | 0 => x
  | t+1 => fun j => moving x t (j-2) ^^ (moving x t (j-1) || moving x t j)

theorem right_cone (x y : Row) (k : Int) (h : ∀ j, k≤j → x j=y j)
    (t : Nat) (j : Int) (hj : k+2*(t:Int)≤j) : moving x t j=moving y t j := by
  induction t generalizing j with
  | zero => exact h j (by omega)
  | succ t ih =>
    simp only [moving]
    rw [ih (j-2) (by omega), ih (j-1) (by omega), ih j (by omega)]

/-- At the left end of the initial cone the input bit is permuted, with its
orientation fixed by the strictly later input sites. -/
theorem pivot_iff (x y : Row) (k : Int) (h : ∀ j, k<j → x j=y j) (t : Nat) :
    moving x t (k+2*(t:Int)) = moving y t (k+2*(t:Int)) ↔ x k=y k := by
  induction t with
  | zero => simp [moving]
  | succ t ih =>
    let j : Int := k+2*((t+1:Nat):Int)
    have el : j-2=k+2*(t:Int) := by dsimp [j]; omega
    have tail : ∀ z, k+1≤z → x z=y z := fun z hz => h z (by omega)
    have em := right_cone x y (k+1) tail t (j-1) (by dsimp [j]; omega)
    have er := right_cone x y (k+1) tail t j (by dsimp [j]; omega)
    change (moving x t (j-2) ^^ (moving x t (j-1) || moving x t j)) =
      (moving y t (j-2) ^^ (moving y t (j-1) || moving y t j)) ↔ x k=y k
    rw [el,em,er,← ih]
    cases moving x t (k+2*(t:Int)) <;> cases moving y t (k+2*(t:Int)) <;>
      cases (moving y t (j-1) || moving y t j) <;> decide

def Pivot (r j : Int) (n : Nat) : Prop := ∃ t : Nat, t<n ∧ j=r-2*(t:Int)

def Codes (base : Row) (r : Int) (n : Nat) (target : Nat → Bool) (x : Row) : Prop :=
  (∀ j, ¬Pivot r j n → x j=base j) ∧ ∀ t, t<n → moving x t r=target t

theorem coding_exists (base : Row) (r : Int) (target : Nat → Bool) (n : Nat) :
    ∃ x, Codes base r n target x := by
  induction n with
  | zero => exact ⟨base,fun _ _ => rfl,fun _ h => False.elim (by omega)⟩
  | succ n ih =>
    obtain ⟨x,hout,hword⟩ := ih
    let k := r-2*(n:Int)
    let y : Row := fun j => if j=k then !(x j) else x j
    have fixedY : ∀ j, ¬Pivot r j (n+1) → y j=base j := by
      intro j hj
      have hk : j≠k := fun eq => hj ⟨n,by omega,eq⟩
      have hi : ¬Pivot r j n := fun ⟨t,ht,he⟩ => hj ⟨t,by omega,he⟩
      simpa [y,hk] using hout j hi
    have fixedX : ∀ j, ¬Pivot r j (n+1) → x j=base j := by
      intro j hj
      exact hout j (fun ⟨t,ht,he⟩ => hj ⟨t,by omega,he⟩)
    by_cases hit : moving x n r=target n
    · refine ⟨x,fixedX,?_⟩
      intro t ht
      by_cases e : t=n
      · simpa [e] using hit
      · exact hword t (by omega)
    · refine ⟨y,fixedY,?_⟩
      have tail : ∀ j, k<j → x j=y j := by
        intro j hj
        have ne : j≠k := by omega
        simp [y,ne]
      intro t ht
      by_cases e : t=n
      · subst t
        have neq : moving x n r≠moving y n r := by
          have hr : k+2*(n:Int)=r := by dsimp [k]; omega
          rw [← hr] 
          apply mt (pivot_iff x y k tail n).mp
          simp [y]
        cases e₁ : moving x n r <;> cases e₂ : moving y n r <;> cases e₃ : target n <;>
          simp_all
      · have earlier : t<n := by omega
        have q := right_cone x y (k+1) (fun z hz => tail z (by omega)) t r
          (by dsimp [k]; omega)
        exact q.symm.trans (hword t earlier)

theorem coding_unique (base : Row) (r : Int) (target : Nat → Bool) (n : Nat)
    (x y : Row) (hx : Codes base r n target x) (hy : Codes base r n target y) : x=y := by
  have allp : ∀ t : Nat, t<n → x (r-2*(t:Int))=y (r-2*(t:Int)) := by
    intro t
    refine Nat.strongRecOn t (fun t before => ?_)
    intro ht
    let k := r-2*(t:Int)
    have tail : ∀ j, k<j → x j=y j := by
      intro j hj
      by_cases pivot : Pivot r j n
      · obtain ⟨u,hu,eq⟩ := pivot
        subst j
        exact before u (by dsimp [k] at hj; omega) hu
      · exact (hx.1 j pivot).trans (hy.1 j pivot).symm
    have edge : k+2*(t:Int)=r := by dsimp [k]; omega
    apply (pivot_iff x y k tail t).mp
    rw [edge, hx.2 t ht, hy.2 t ht]
  funext j
  by_cases pivot : Pivot r j n
  · obtain ⟨t,ht,eq⟩ := pivot
    subst j
    exact allp t ht
  · exact (hx.1 j pivot).trans (hy.1 j pivot).symm

theorem finite_trace_bijection (base : Row) (r : Int) (n : Nat) (target : Nat → Bool) :
    ∃ x, Codes base r n target x ∧ ∀ y, Codes base r n target y → y=x := by
  obtain ⟨x,hx⟩ := coding_exists base r target n
  exact ⟨x,hx,fun y hy => coding_unique base r target n y x hy hx⟩

end Rule30TracePivot

#print axioms Rule30TracePivot.right_cone
#print axioms Rule30TracePivot.pivot_iff
#print axioms Rule30TracePivot.coding_exists
#print axioms Rule30TracePivot.coding_unique
#print axioms Rule30TracePivot.finite_trace_bijection
