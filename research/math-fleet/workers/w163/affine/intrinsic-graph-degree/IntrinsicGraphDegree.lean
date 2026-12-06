import Lean

namespace W163IntrinsicGraphDegree

def bx (a b : Bool) : Bool := if a then !b else b

theorem bx_comm (a b : Bool) : bx a b = bx b a := by cases a <;> cases b <;> rfl
theorem bx_same (a : Bool) : bx a a = false := by cases a <;> rfl
theorem bx_interchange (a b c d : Bool) :
    bx (bx a b) (bx c d) = bx (bx a c) (bx b d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

def defect {α : Type} (add : α → α → α) (q : α → α → Bool)
    (x y z : α) : Bool :=
  bx (bx (q x y) (q (add x y) z)) (bx (q y z) (q x (add y z)))

def boundary {α : Type} (add : α → α → α) (f : α → Bool) (x y : α) : Bool :=
  bx (bx (f x) (f y)) (f (add x y))

theorem boundary_bits (a b c ab bc abc : Bool) :
    bx (bx (bx (bx a b) ab) (bx (bx ab c) abc))
      (bx (bx (bx b c) bc) (bx (bx a bc) abc)) = false := by
  cases a <;> cases b <;> cases c <;> cases ab <;> cases bc <;> cases abc <;> rfl

theorem defect_boundary_zero {α : Type} (add : α → α → α) (f : α → Bool)
    (hassoc : ∀ x y z, add (add x y) z = add x (add y z))
    (x y z : α) : defect add (boundary add f) x y z = false := by
  unfold defect boundary
  rw [hassoc x y z]
  exact boundary_bits _ _ _ _ _ _

def edgeXor {α : Type} (q r : α → α → Bool) (x y : α) : Bool := bx (q x y) (r x y)

theorem defect_linear {α : Type} (add : α → α → α) (q r : α → α → Bool)
    (x y z : α) :
    defect add (edgeXor q r) x y z = bx (defect add q x y z) (defect add r x y z) := by
  unfold defect edgeXor
  rw [bx_interchange (q x y) (r x y),
      bx_interchange (q y z) (r y z),
      bx_interchange (bx (q x y) (q (add x y) z))
        (bx (r x y) (r (add x y) z))]

theorem defect_gauge {α : Type} (add : α → α → α) (q : α → α → Bool)
    (f : α → Bool) (hassoc : ∀ x y z, add (add x y) z = add x (add y z))
    (x y z : α) :
    defect add (edgeXor q (boundary add f)) x y z = defect add q x y z := by
  rw [defect_linear, defect_boundary_zero add f hassoc x y z]
  cases defect add q x y z <;> rfl

def arm {α : Type} (add : α → α → α) (q : α → α → Bool)
    (x y z : α) : Bool := bx (q x y) (q (add x y) z)

theorem defect_arms {α : Type} (add : α → α → α) (q : α → α → Bool)
    (hsym : ∀ x y, q x y = q y x) (x y z : α) :
    defect add q x y z = bx (arm add q x y z) (arm add q y z x) := by
  unfold defect arm
  rw [hsym x (add y z)]

theorem cyclic_bits (a b c : Bool) : bx (bx (bx a b) (bx b c)) (bx c a) = false := by
  cases a <;> cases b <;> cases c <;> rfl

theorem defect_cyclic {α : Type} (add : α → α → α) (q : α → α → Bool)
    (hsym : ∀ x y, q x y = q y x) (x y z : α) :
    bx (bx (defect add q x y z) (defect add q y z x)) (defect add q z x y) = false := by
  rw [defect_arms add q hsym x y z, defect_arms add q hsym y z x,
      defect_arms add q hsym z x y]
  exact cyclic_bits _ _ _

theorem defect_reverse {α : Type} (add : α → α → α) (q : α → α → Bool)
    (hcomm : ∀ x y, add x y = add y x) (hsym : ∀ x y, q x y = q y x)
    (x y z : α) : defect add q x y z = defect add q z y x := by
  unfold defect
  rw [hsym z y, hcomm z y, hsym (add y z) x, hsym y x, hcomm y x,
      hsym z (add x y)]
  exact bx_comm _ _

theorem defect_outer_repeat {α : Type} (add : α → α → α) (q : α → α → Bool)
    (hcomm : ∀ x y, add x y = add y x) (hsym : ∀ x y, q x y = q y x)
    (x y : α) : defect add q x y x = false := by
  unfold defect
  rw [hsym y x, hcomm y x, hsym x (add x y)]
  exact bx_same _

def twAdd {α : Type} (add : α → α → α) (q : α → α → Bool)
    (x y : α × Bool) : α × Bool :=
  (add x.1 y.1, bx (bx x.2 y.2) (q x.1 y.1))

theorem twisted_bits (a b c p q r s : Bool)
    (h : bx (bx p q) (bx r s) = false) :
    bx (bx (bx (bx a b) p) c) q = bx (bx a (bx (bx b c) r)) s := by
  cases a <;> cases b <;> cases c <;> cases p <;> cases q <;> cases r <;> cases s <;>
    simp_all [bx]

theorem twisted_assoc {α : Type} (add : α → α → α) (q : α → α → Bool)
    (hassoc : ∀ x y z, add (add x y) z = add x (add y z))
    (hzero : ∀ x y z, defect add q x y z = false)
    (x y z : α × Bool) :
    twAdd add q (twAdd add q x y) z = twAdd add q x (twAdd add q y z) := by
  apply Prod.ext
  · exact hassoc x.1 y.1 z.1
  · exact twisted_bits _ _ _ _ _ _ _ (hzero x.1 y.1 z.1)

theorem mixed_edge_gauge (g p p' a f : Bool) :
    (g = bx (bx p p') a) ↔ (bx g f = bx (bx p p') (bx a f)) := by
  cases g <;> cases p <;> cases p' <;> cases a <;> cases f <;> decide

#print axioms defect_boundary_zero
#print axioms defect_linear
#print axioms defect_gauge
#print axioms defect_cyclic
#print axioms defect_reverse
#print axioms defect_outer_repeat
#print axioms twisted_assoc
#print axioms mixed_edge_gauge

end W163IntrinsicGraphDegree
