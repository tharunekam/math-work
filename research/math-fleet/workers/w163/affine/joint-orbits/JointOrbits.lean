import Mathlib

namespace W163.JointOrbits

def defect {R : Type*} [Ring R] (a : R) : R := a*a-a

theorem polarization {R : Type*} [Ring R] (a e f : R) :
    defect (a+e+f)-defect (a+e)-defect (a+f)+defect a = e*f+f*e := by
  unfold defect
  noncomm_ring

theorem center_left {K : Type*} (f : ℕ → ℕ → K) (N : ℕ)
    (hs : ∀ a b, a+1 ≤ N → b+1 ≤ N → f a (b+1) = f (a+1) b)
    (a d : ℕ) (hb : a+2*d ≤ N) :
    f a (a+2*d) = f (a+d) (a+d) := by
  induction d generalizing a with
  | zero => simp
  | succ d ih =>
    have h1 : a+2*(d+1) = (a+2*d+1)+1 := by omega
    rw [h1, hs a (a+2*d+1) (by omega) (by omega)]
    rw [show a+2*d+1 = a+1+2*d by omega]
    calc
      _ = f (a+1+d) (a+1+d) := ih (a+1) (by omega)
      _ = _ := by congr 1 <;> omega

theorem center_axis {K : Type*} (f : ℕ → ℕ → K) (N : ℕ)
    (hs : ∀ a b, a+1 ≤ N → b+1 ≤ N → f a (b+1) = f (a+1) b)
    (a b : ℕ) (ha : a ≤ N) (hb : b ≤ N) (he : (a+b)%2=0) :
    f a b = f ((a+b)/2) ((a+b)/2) := by
  by_cases h : a ≤ b
  · let d := (b-a)/2
    have hd : b=a+2*d := by dsimp [d]; omega
    have hm : (a+b)/2=a+d := by omega
    calc
      f a b = f a (a+2*d) := by rw [← hd]
      _ = f (a+d) (a+d) := center_left f N hs a d (by omega)
      _ = _ := by rw [hm]
  · let d := (a-b)/2
    have hd : a=b+2*d := by dsimp [d]; omega
    have hm : (a+b)/2=b+d := by omega
    have ht : ∀ u v, u+1 ≤ N → v+1 ≤ N →
        f (v+1) u = f v (u+1) := by
      intro u v hu hv
      exact (hs v u hv hu).symm
    calc
      f a b = f (b+2*d) b := by rw [← hd]
      _ = f (b+d) (b+d) := center_left (fun u v => f v u) N ht b d (by omega)
      _ = _ := by rw [hm]

def diagonal (p : ℕ × ℕ) : ℕ × ℕ :=
  ((p.1+p.2)/2, (p.1+p.2)/2)

theorem balance_list {K : Type*} (f : List (ℕ × ℕ) → K)
    (h : ∀ (pre : List (ℕ × ℕ)) (p : ℕ × ℕ) (post : List (ℕ × ℕ)),
      (p.1+p.2)%2=0 →
      f (pre ++ (p::post)) = f (pre ++ (diagonal p::post)))
    (xs pre : List (ℕ × ℕ)) (he : ∀ p ∈ xs, (p.1+p.2)%2=0) :
    f (pre ++ xs) = f (pre ++ xs.map diagonal) := by
  induction xs generalizing pre with
  | nil => simp
  | cons p xs ih =>
    have hp : (p.1+p.2)%2=0 := he p (by simp)
    have ht : ∀ q ∈ xs, (q.1+q.2)%2=0 := by
      intro q hq
      exact he q (by simp [hq])
    calc
      _ = f (pre ++ (diagonal p::xs)) := h pre p xs hp
      _ = f ((pre ++ [diagonal p]) ++ xs) := by simp
      _ = f ((pre ++ [diagonal p]) ++ xs.map diagonal) :=
        ih (pre ++ [diagonal p]) ht
      _ = _ := by simp

theorem diagonal_list_zero {K : Type*} [Zero K] (f : List (ℕ × ℕ) → K)
    (h : ∀ (pre : List (ℕ × ℕ)) (p : ℕ × ℕ) (post : List (ℕ × ℕ)),
      (p.1+p.2)%2=0 →
      f (pre ++ (p::post)) = f (pre ++ (diagonal p::post)))
    (hd : ∀ xs, (∀ p ∈ xs, p.1=p.2) → f xs=0)
    (xs : List (ℕ × ℕ)) (he : ∀ p ∈ xs, (p.1+p.2)%2=0) :
    f xs = 0 := by
  have hb := balance_list f h xs [] he
  simp only [List.nil_append] at hb
  rw [hb]
  apply hd
  intro p hp
  obtain ⟨q, _, rfl⟩ := List.mem_map.mp hp
  rfl

#print axioms polarization
#print axioms center_left
#print axioms center_axis
#print axioms balance_list
#print axioms diagonal_list_zero

end W163.JointOrbits
