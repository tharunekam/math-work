namespace W163GeneralGraphDegree

def bx (a b : Bool) : Bool := if a then !b else b

theorem bx_same (a : Bool) : bx a a = false := by cases a <;> rfl
theorem bx_zero_left (a : Bool) : bx false a = a := rfl
theorem bx_interchange (a b c d : Bool) :
    bx (bx a b) (bx c d) = bx (bx a c) (bx b d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

def cubeParity : (n : Nat) → (List Bool → Bool) → Bool
  | 0, f => f []
  | n+1, f => bx (cubeParity n (fun x => f (false :: x)))
                  (cubeParity n (fun x => f (true :: x)))

def monomial : List Bool → List Bool → Bool
  | [], _ => true
  | _ :: _, [] => false
  | b :: bs, x :: xs => (!b || x) && monomial bs xs

def polynomial : List (List Bool) → List Bool → Bool
  | [], _ => false
  | m :: ms, xs => bx (monomial m xs) (polynomial ms xs)

theorem cubeParity_zero (n : Nat) :
    cubeParity n (fun _ => false) = false := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change bx (cubeParity n (fun _ => false)) (cubeParity n (fun _ => false)) = false
    rw [ih]
    rfl

theorem cubeParity_xor (n : Nat) (f g : List Bool → Bool) :
    cubeParity n (fun x => bx (f x) (g x)) =
      bx (cubeParity n f) (cubeParity n g) := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    change bx (cubeParity n (fun x => bx (f (false :: x)) (g (false :: x))))
      (cubeParity n (fun x => bx (f (true :: x)) (g (true :: x)))) =
      bx (bx (cubeParity n (fun x => f (false :: x))) (cubeParity n (fun x => f (true :: x))))
         (bx (cubeParity n (fun x => g (false :: x))) (cubeParity n (fun x => g (true :: x))))
    rw [ih, ih, bx_interchange]

theorem cubeParity_monomial (m : List Bool) :
    cubeParity m.length (monomial m) = m.all id := by
  induction m with
  | nil => rfl
  | cons b bs ih =>
    cases b
    · change bx (cubeParity bs.length (monomial bs))
        (cubeParity bs.length (monomial bs)) = false
      exact bx_same _
    · change bx (cubeParity bs.length (fun _ => false))
        (cubeParity bs.length (monomial bs)) = bs.all id
      rw [cubeParity_zero, ih]
      rfl

theorem cubeParity_polynomial (n : Nat) (ms : List (List Bool))
    (h : ∀ m ∈ ms, m.length = n ∧ m.all id = false) :
    cubeParity n (polynomial ms) = false := by
  induction ms with
  | nil => exact cubeParity_zero n
  | cons m ms ih =>
    change cubeParity n (fun xs => bx (monomial m xs) (polynomial ms xs)) = false
    rw [cubeParity_xor]
    have hm := h m (by simp)
    have hmon := cubeParity_monomial m
    rw [hm.1, hm.2] at hmon
    have ht : ∀ a ∈ ms, a.length = n ∧ a.all id = false := by
      intro a ha
      exact h a (by simp [ha])
    rw [hmon, ih ht]
    rfl

def tri {α : Type} (g : α → α → Bool) (x y z : α) : Bool :=
  bx (bx (g x y) (g x z)) (g y z)

def switch {α : Type} (g : α → α → Bool) (p : α → Bool)
    (x y : α) : Bool := bx (bx (g x y) (p x)) (p y)

theorem tri_switch {α : Type} (g : α → α → Bool) (p : α → Bool)
    (x y z : α) : tri (switch g p) x y z = tri g x y z := by
  unfold tri switch
  cases g x y <;> cases g x z <;> cases g y z <;>
    cases p x <;> cases p y <;> cases p z <;> rfl

-- Given the old square zero and one-sided/mixed differences zero,
-- the fourth edge type is zero. No geometric hypothesis is hidden here.
theorem fourth_zero (a b c d : Bool)
    (ha : a = false) (hb : bx b a = false) (hc : bx c a = false)
    (hd : bx (bx (bx d b) c) a = false) : d = false := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all [bx]

theorem two_coset_zero {α : Type} (q : α → α → Bool) (S : α → α)
    (H : α → Prop) (h0 : ∀ x y, H x → H y → q x y = false)
    (hsym : ∀ x y, q x y = q y x)
    (hP : ∀ x y, H x → H y → bx (q (S x) y) (q x y) = false)
    (hR : ∀ x y, H x → H y →
      bx (bx (bx (q (S x) (S y)) (q (S x) y)) (q x (S y))) (q x y) = false)
    (x y : α) (hx : H x) (hy : H y) (a b : Bool) :
    q (if a then S x else x) (if b then S y else y) = false := by
  have hxy := h0 x y hx hy
  have hp := hP x y hx hy
  have hp' := hP y x hy hx
  rw [hsym (S y) x, hsym y x] at hp'
  have hboth := fourth_zero (q x y) (q (S x) y) (q x (S y)) (q (S x) (S y))
    hxy hp hp' (hR x y hx hy)
  have hleft : q (S x) y = false := by
    rw [hxy] at hp
    cases h : q (S x) y <;> simp_all [bx]
  have hright : q x (S y) = false := by
    rw [hxy] at hp'
    cases h : q x (S y) <;> simp_all [bx]
  cases a <;> cases b
  · exact hxy
  · exact hright
  · exact hleft
  · exact hboth

#print axioms cubeParity_zero
#print axioms cubeParity_xor
#print axioms cubeParity_monomial
#print axioms cubeParity_polynomial
#print axioms tri_switch
#print axioms fourth_zero
#print axioms two_coset_zero

end W163GeneralGraphDegree
