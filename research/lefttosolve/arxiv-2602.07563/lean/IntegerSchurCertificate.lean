import SchurPair

namespace WastlundIntegerSchur
open WastlundSchurPair

/-- Integer coefficient vectors, in ascending powers. -/
def plus : List ℤ → List ℤ → List ℤ
  | [], ys => ys
  | x :: xs, [] => x :: xs
  | x :: xs, y :: ys => (x+y) :: plus xs ys

def mulC (a : ℤ) (p : List ℤ) := p.map (a * ·)
def mix (a b : ℤ) (p q : List ℤ) := plus (mulC a p) (mulC b (0::q))

noncomputable def value (u : ℂ) : List ℤ → ℂ
  | [] => 0
  | x :: xs => (x:ℂ) + u*value u xs

theorem value_plus (u : ℂ) (p q : List ℤ) :
    value u (plus p q) = value u p + value u q := by
  induction p generalizing q with
  | nil => simp [plus,value]
  | cons x xs ih =>
    cases q with
    | nil => simp [plus,value]
    | cons y ys => simp only [plus,value,Int.cast_add,ih]; ring

theorem value_mulC (a : ℤ) (u : ℂ) (p : List ℤ) :
    value u (mulC a p) = (a:ℂ) * value u p := by
  induction p with
  | nil => simp [mulC,value]
  | cons x xs ih =>
    change ((a*x:ℤ):ℂ) + u*value u (mulC a xs) = (a:ℂ)*((x:ℂ)+u*value u xs)
    rw [Int.cast_mul, ih]; ring

theorem value_mix (a b : ℤ) (u : ℂ) (p q : List ℤ) :
    value u (mix a b p q) = (a:ℂ)*value u p + (b:ℂ)*(u*value u q) := by
  simp [mix,value_plus,value_mulC,value]

/-- The fast producer is untrusted: soundness uses the two exact integer
identities below and never assumes that this is the right gcd or quotient. -/
def descend (p : List ℤ) : List ℤ :=
  let a := p.headD 0
  let b := p.reverse.headD 0
  let w := (List.zipWith (fun x y => a*x-b*y) p p.reverse).dropLast
  let g := w.foldl (fun h x => Nat.gcd h x.natAbs) 0
  w.map (fun x => x / (g:ℤ))

def checks : ℕ → List ℤ → Bool
  | 0, p => decide (p = [p.headD 0] ∧ p.headD 0 ≠ 0)
  | n+1, p =>
    let a := p.headD 0
    let b := p.reverse.headD 0
    let q := descend p
    let c := q.headD 0
    decide (|b| < |a| ∧ c ≠ 0 ∧ mulC c p = mix a b q q.reverse ∧
      mulC c p.reverse = mix b a q q.reverse) && checks n q

theorem sound (n : ℕ) (p : List ℤ) (hc : checks n p = true) (u : ℂ) (hu : ‖u‖ ≤ 1) :
    Good (value u p) (value u p.reverse) := by
  induction n generalizing p with
  | zero =>
    have h : p = [p.headD 0] ∧ p.headD 0 ≠ 0 := of_decide_eq_true hc
    generalize ha : p.headD 0 = a at h
    obtain ⟨rfl,ha'⟩ := h
    simp only [List.reverse_cons,List.reverse_nil,List.nil_append,value,mul_zero,add_zero]
    exact initial (by exact_mod_cast ha')
  | succ n ih =>
    let q := descend p
    let a := p.headD 0
    let b := p.reverse.headD 0
    let c := q.headD 0
    change (decide (|b| < |a| ∧ c ≠ 0 ∧ mulC c p = mix a b q q.reverse ∧
      mulC c p.reverse = mix b a q q.reverse) && checks n q) = true at hc
    obtain ⟨hr,hn⟩ := Bool.and_eq_true_iff.mp hc
    obtain ⟨hs, hcn, h1, h2⟩ := of_decide_eq_true hr
    have hs' : |(b:ℝ)| < |(a:ℝ)| := by exact_mod_cast hs
    have hL := WastlundSchurPair.lift hs' (ih q hn) hu
    have f := congrArg (value u) h1
    have r := congrArg (value u) h2
    simp only [value_mulC,value_mix] at f r
    push_cast at hL
    rw [←f, ←r] at hL
    exact WastlundSchurPair.scale (by exact_mod_cast hcn) hL

theorem nonzero (n : ℕ) (p : List ℤ) (hc : checks n p = true)
    (u : ℂ) (hu : ‖u‖ ≤ 1) : value u p ≠ 0 := (sound n p hc u hu).1

end WastlundIntegerSchur
