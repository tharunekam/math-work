import W51WallDiagonalSharp
import W51WallFullFibre
import W51WallFibreExceptions

/-! Every abstract stack and finite terminal word can be realized
together by a physically evolving, finitely supported western half.
Consequently the exact depth delay has finite-spacetime witnesses
for every preceding terminal word, with independently prescribed
boundary histories. -/
namespace W51.WallDiagonalPhysical

open W51.ForcedHalf W51.WallCascade W51.WallCascadePhysical W51.WallFullFibre
open W51.WallDiagonal W51.WallDiagonalSharp

def layout (w b : Nat → Bool) : Nat → List Pair
  | 0 => []
  | k+1 => (w k,b k)::layout w b k

theorem layout_congr (w v b c : Nat → Bool) (k : Nat)
    (wall : ∀ t, t<k → w t=v t) (edge : ∀ t, t<k → b t=c t) :
    layout w b k=layout v c k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change (w k,b k)::layout w b k=(v k,c k)::layout v c k
    rw [wall k (by omega),edge k (by omega),
      ih (fun t ht => wall t (by omega)) (fun t ht => edge t (by omega))]

private theorem histories (a : List Pair) : ∃ w b : Nat → Bool, layout w b a.length=a := by
  induction a with
  | nil => exact ⟨fun _ => false,fun _ => false,rfl⟩
  | cons s a ih =>
    obtain ⟨w,b,seen⟩ := ih
    let v (t : Nat) := if t=a.length then s.1 else w t
    let c (t : Nat) := if t=a.length then s.2 else b t
    have prev : layout v c a.length=layout w b a.length := by
      apply layout_congr
      · intro t ht
        exact if_neg (by omega)
      · intro t ht
        exact if_neg (by omega)
    refine ⟨v,c,?_⟩
    change (v a.length,c a.length)::layout v c a.length=s::a
    rw [prev,seen]
    simp [v,c]

theorem boundary_stack (w : Nat → Bool) (X : Nat → Nat → Bool) (k : Nat) :
    tower w X 0 0 k=layout w (fun t => X t 0) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change (w (0+k),X (0+k) 0)::tower w X 0 0 k=(w k,X k 0)::layout w (fun t => X t 0) k
    rw [Nat.zero_add,ih]

private theorem cone (w u v : Nat → Bool) (R : Nat) (same : ∀ j, j<R → u j=v j)
    (t j : Nat) (small : j+t<R) : simulate w u t j=simulate w v t j := by
  have ex := simulate_evolves w u
  have ey := simulate_evolves w v
  induction t generalizing j with
  | zero => exact same j (by omega)
  | succ t ih =>
    cases j with
    | zero =>
      rw [ex.1,ey.1,ih 1 (by omega),ih 0 (by omega)]
    | succ j =>
      rw [ex.2,ey.2,ih (j+2) (by omega),ih (j+1) (by omega),ih j (by omega)]

def Realizes (k : Nat) (a : List Pair) (xs : List Bool) (w u : Nat → Bool) : Prop :=
  (∀ j, k+xs.length≤j → u j=false) ∧ tower w (simulate w u) 0 0 k=a ∧
    read (simulate w u k) 0 xs.length=xs

/-- The initial row is already white from k+length(xs) on. No
assumption on the supplied initial stack or observed word is needed. -/
theorem finite_realization (k : Nat) (a : List Pair) (ha : a.length=k) (xs : List Bool) :
    ∃ w u : Nat → Bool, Realizes k a xs w u := by
  obtain ⟨w,b,shape⟩ := histories a
  rw [ha] at shape
  let y := fun j => xs.getD j false
  let original := lift w b k y
  let R := k+xs.length
  let u (j : Nat) := if j<R then original j else false
  have initial (j : Nat) (hj : j<R) : u j=original j := if_pos hj
  have spec := lift_spec w b k y
  have reliable (t j : Nat) (hj : j+t<R) : simulate w u t j=simulate w original t j :=
    cone w u original R initial t j hj
  refine ⟨w,u,?_,?_,?_⟩
  · intro j hj
    exact if_neg (by dsimp only [R]; omega)
  · rw [boundary_stack,← shape]
    apply layout_congr
    · exact fun _ _ => rfl
    · intro t ht
      exact (reliable t 0 (by dsimp only [R]; omega)).trans (spec.2 t ht)
  · apply W51.WallFibreExceptions.read_list
    intro i hi
    rw [Nat.zero_add,reliable k i (by dsimp only [R]; omega)]
    exact congrFun spec.1 i

private theorem length_section (s : Nat → Pair) (j k : Nat) : (towerSection s j k).length=k := by
  induction k generalizing j with
  | zero => rfl
  | succ k ih => simp only [towerSection,List.length_cons,ih]

private theorem endpoint {k : Nat} {a : List Pair} {xs : List Bool} {w u : Nat → Bool}
    (real : Realizes k a xs w u) :
    run xs a=tower w (simulate w u) 0 xs.length k := by
  have sc := scans (simulate_evolves w u) 0 k 0 xs.length
  simpa only [Nat.zero_add,real.2.1,real.2.2] using sc

/-- For every word up to the penultimate cell, two finite physical
half-lines realize the same recorded output. The accumulated towers
remain different there, and any common next bit merges them. -/
theorem sharp_histories (n : Nat) (xs : List Bool) (size : xs.length=n) :
    ∃ w u v z : Nat → Bool,
      let a := towerSection (left (choice n)) 0 (n+1)
      let b := towerSection (right (choice n)) 0 (n+1)
      Realizes (n+1) a xs w u ∧ Realizes (n+1) b xs v z ∧
      tower w (simulate w u) 0 n (n+1)≠tower v (simulate v z) 0 n (n+1) ∧
      ∀ bit : Bool, dispatch (tower w (simulate w u) 0 n (n+1)) bit=
        dispatch (tower v (simulate v z) 0 n (n+1)) bit := by
  let a := towerSection (left (choice n)) 0 (n+1)
  let b := towerSection (right (choice n)) 0 (n+1)
  obtain ⟨w,u,l⟩ := finite_realization (n+1) a (length_section _ _ _) xs
  obtain ⟨v,z,r⟩ := finite_realization (n+1) b (length_section _ _ _) xs
  have le := endpoint l
  have re := endpoint r
  rw [size] at le re
  refine ⟨w,u,v,z,l,r,?_,?_⟩
  · rw [← le,← re]
    exact every_short_word n xs size
  · intro bit
    rw [← le,← re]
    have both := cleared (n+1) (choice n) (xs++[bit]) (by simp [size])
    rw [append_run,append_run] at both
    exact both

#print axioms finite_realization
#print axioms sharp_histories
end W51.WallDiagonalPhysical
