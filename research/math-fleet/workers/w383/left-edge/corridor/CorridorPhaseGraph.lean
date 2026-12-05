import FiniteCorridorSpectrum

/-! An odd far driver and a complemented near driver determine a phase-swapped
walk in the precise signed graph used by the temporal Rule 30 corridor checker. -/

namespace Rule30Corridor

structure PhasePair (V : Type) where
  left : V
  right : V
  charge : Bool

def swap {V : Type} (u : PhasePair V) : PhasePair V := ⟨u.right,u.left,!u.charge⟩

def phaseEdge {V : Type} (edge : V → V → Prop) (near far : V → Bool)
    (u v : PhasePair V) : Prop :=
  near u.left ≠ near u.right ∧ near v.left ≠ near v.right ∧
  edge u.left v.left ∧ edge u.right v.right ∧
  v.charge = xor u.charge (xor (far u.left) (far u.right))

theorem swap_involutive {V : Type} (u : PhasePair V) : swap (swap u)=u := by
  cases u with
  | mk a b c => cases c <;> rfl

theorem swap_edge {V : Type} (edge : V → V → Prop) (near far : V → Bool) (u v : PhasePair V)
    (h : phaseEdge edge near far u v) : phaseEdge edge near far (swap u) (swap v) := by
  obtain ⟨une,vne,l,r,par⟩ := h
  refine ⟨Ne.symm une,Ne.symm vne,r,l,?_⟩
  change !v.charge=xor (!u.charge) (xor (far u.right) (far u.left))
  rw [par]
  cases u.charge <;> cases far u.left <;> cases far u.right <;> rfl

/-- XOR of the first n labels, in increasing temporal order. -/
def parity (f : Nat → Bool) : Nat → Bool
  | 0 => false
  | n+1 => xor (parity f n) (f n)

theorem parity_append (f : Nat → Bool) (p q : Nat) :
    parity f (p+q)=xor (parity f p) (parity (fun t=>f (p+t)) q) := by
  induction q with
  | zero => cases hp : parity f p <;> simp [parity,hp]
  | succ q ih =>
    change xor (parity f (p+q)) (f (p+q))=
      xor (parity f p) (xor (parity (fun t=>f (p+t)) q) (f (p+q)))
    rw [ih]
    cases parity f p <;> cases parity (fun t=>f (p+t)) q <;> cases f (p+q) <;> rfl

theorem parity_xor (f g : Nat → Bool) (n : Nat) :
    parity (fun t=>xor (f t) (g t)) n=xor (parity f n) (parity g n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [parity,ih]
    cases parity f n <;> cases parity g n <;> cases f n <;> cases g n <;> rfl

theorem path_of_steps {V : Type} {edge : V → V → Prop} (z : Nat → V)
    (law : ∀t, edge (z t) (z (t+1))) (t : Nat) : Walk edge t (z 0) (z t) := by
  induction t with
  | zero => exact Walk.nil _
  | succ t ih =>
    exact ih.join (Walk.step (law t) (Walk.nil _))

/-- Every scalar closed word satisfying the local three conditions gives an exact
signed-graph path whose end is the phase swap of its start. -/
theorem odd_period_path {V : Type} (edge : V → V → Prop) (near far : V → Bool)
    (z : Nat → V) (p : Nat) (law : ∀t,edge (z t) (z (t+1)))
    (cycle : z (p+p)=z 0) (anti : ∀t,near (z t) ≠ near (z (p+t)))
    (odd : parity (fun t => far (z t)) (p+p)=true) :
    ∃u : PhasePair V, Walk (phaseEdge edge near far) p u (swap u) := by
  let b := fun t => far (z t)
  let a := fun t => xor (b t) (b (p+t))
  let s := fun t => PhasePair.mk (z t) (z (p+t)) (parity a t)
  have moves (t : Nat) : phaseEdge edge near far (s t) (s (t+1)) :=
    ⟨anti t,anti (t+1),law t,law (p+t),rfl⟩
  have ends : parity a p=true := by
    rw [show parity a p=xor (parity b p) (parity (fun t=>b (p+t)) p) by
      exact parity_xor b (fun t=>b (p+t)) p,←parity_append]
    exact odd
  have stop : s p=swap (s 0) := by
    change PhasePair.mk (z p) (z (p+p)) (parity a p)=PhasePair.mk (z (p+0)) (z 0) true
    rw [cycle,ends]
  refine ⟨s 0,?_⟩
  rw [←stop]
  exact path_of_steps s moves p

end Rule30Corridor
#print axioms Rule30Corridor.swap_involutive
#print axioms Rule30Corridor.swap_edge
#print axioms Rule30Corridor.parity_append
#print axioms Rule30Corridor.parity_xor
#print axioms Rule30Corridor.odd_period_path
