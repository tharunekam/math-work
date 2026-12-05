module
public import OrbitLayers
public import CassiniFibers

@[expose] public section
namespace A154258.Gaps

variable {K : Type*} [Field K]

def pairStep (u : K × K) : K × K := (u.2,u.1+u.2)
def lifted (x y : K) : K × K × K := (x^2,x*y,y^2)
def liftedStep (u : K × K × K) : K × K × K :=
  (u.2.2,u.2.1+u.2.2,u.1+2*u.2.1+u.2.2)

theorem pairStep_injective : Function.Injective (pairStep (K := K)) := by
  have inverse : Function.LeftInverse (fun w : K × K => (w.2-w.1,w.1)) pairStep := by
    rintro ⟨x,y⟩
    ext <;> simp [pairStep]
  exact inverse.injective

theorem liftedStep_injective : Function.Injective (liftedStep (K := K)) := by
  have inverse : Function.LeftInverse
      (fun w : K × K × K => (w.2.2-2*w.2.1+w.1,w.2.1-w.1,w.1)) liftedStep := by
    rintro ⟨x,y,z⟩
    ext <;> simp [liftedStep]
    all_goals ring
  exact inverse.injective

def pairAt (K : Type*) [Field K] (n : Nat) : K × K := (Nat.fib n,Nat.fib (n+1))
def squareAt (K : Type*) [Field K] (n : Nat) : K × K × K :=
  lifted (Nat.fib n : K) (Nat.fib (n+1) : K)

theorem pairAt_next (n : Nat) : pairAt K (n+1)=pairStep (pairAt K n) := by
  change ((Nat.fib (n+1) : K),(Nat.fib (n+2) : K)) = _
  simp [pairAt,pairStep,Nat.fib_add_two]

theorem squareAt_next (n : Nat) : squareAt K (n+1)=liftedStep (squareAt K n) := by
  change lifted (Nat.fib (n+1) : K) (Nat.fib (n+2) : K) = _
  rw [Nat.fib_add_two,Nat.cast_add]
  ext <;> simp [squareAt,lifted,liftedStep] <;> ring

theorem ordinary_states {x y u v : K} (hx : x=u) (h : invariant x y=invariant u v) :
    (x,y)=(u,v) ∨ (x,y)=(u,u-v) := by
  subst x
  rcases ordinary_fiber h with hy | hy
  · exact Or.inl (by rw [hy])
  · exact Or.inr (by rw [hy])

theorem lifted_of_signed {x y u v : K} (h : signedEq x y u v) : lifted x y=lifted u v := by
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · rfl
  · simp [lifted]

theorem square_states {x y u v : K} (hx : x^2=u^2) (h : invariant x y=invariant u v) :
    lifted x y=lifted u v ∨ lifted x y=lifted u (u-v) :=
  (signed_square_fiber hx h).imp lifted_of_signed lifted_of_signed

theorem ordinary_phase_layer [Finite K] (r : Nat) (c : K) :
    ∃ l : Layer, ∀ j, l.safe j ↔ (Nat.fib (r+6*j) : K) ≠ c := by
  obtain ⟨d,hd,cycle⟩ := phase_period (pairAt K) pairStep pairStep_injective pairAt_next r
  apply layer_of_two_states (fun j => pairAt K (r+6*j)) (fun z => z.1=c) hd cycle
  intro i hi
  let u : K := Nat.fib (r+6*i)
  let v : K := Nat.fib (r+6*i+1)
  refine ⟨(u,u-v),?_⟩
  intro j hj
  exact ordinary_states (hj.trans hi.symm)
    ((fibInvariant_phase (K := K) r j).trans (fibInvariant_phase (K := K) r i).symm)

theorem square_phase_layer [Finite K] (r : Nat) (c : K) :
    ∃ l : Layer, ∀ j, l.safe j ↔ (Nat.fib (r+6*j) : K)^2 ≠ c := by
  obtain ⟨d,hd,cycle⟩ := phase_period (squareAt K) liftedStep liftedStep_injective squareAt_next r
  apply layer_of_two_states (fun j => squareAt K (r+6*j)) (fun z => z.1=c) hd cycle
  intro i hi
  let u : K := Nat.fib (r+6*i)
  let v : K := Nat.fib (r+6*i+1)
  refine ⟨lifted u (u-v),?_⟩
  intro j hj
  exact square_states (hj.trans hi.symm)
    ((fibInvariant_phase (K := K) r j).trans (fibInvariant_phase (K := K) r i).symm)

end A154258.Gaps
#print axioms A154258.Gaps.ordinary_phase_layer
#print axioms A154258.Gaps.square_phase_layer
