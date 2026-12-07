prelude
import Init.Omega

namespace Rule30LeftDecoder
def tick (l c r : Bool) : Bool := l ^^ (c || r)

def bit : Bool → Nat
  | false => 0
  | true => 1

def Law (x : Nat → Int → Bool) : Prop :=
  ∀ t z, x (t+1) z = tick (x t (z-1)) (x t z) (x t (z+1))

/-- The two bits recorded at each effective symbol. The last center bit
of a finite word is supplied separately. -/
inductive Symbol where
  | whiteOff
  | whiteOn
  | black
  deriving DecidableEq

def symbol (b e : Bool) : Symbol := if b then .black else if e then .whiteOn else .whiteOff

theorem symbol_spec : ∀ b e c f : Bool,
    symbol b e = symbol c f ↔ (b=c ∧ (b || e)=(c || f)) := by decide

private theorem west (x : Nat → Int → Bool) (law : Law x) (t : Nat) (z : Int) :
    x t (z-1) = x (t+1) z ^^ (x t z || x t (z+1)) := by
  rw [law]
  have inv : ∀ l b e : Bool, l = tick l b e ^^ (b || e) := by decide
  exact inv _ _ _

/-- Equal effective words and equal final center bits give equal entire
western triangles. The eastern boundary remains arbitrary in both orbits. -/
theorem triangle (x y : Nat → Int → Bool) (lx : Law x) (ly : Law y)
    (a b n : Nat) (z w : Int)
    (word : ∀ t : Nat, t<n → symbol (x (a+t) z) (x (a+t) (z+1)) =
      symbol (y (b+t) w) (y (b+t) (w+1)))
    (last : x (a+n) z = y (b+n) w) (j t : Nat) (room : j+t ≤ n) :
    x (a+t) (z-(j:Int)) = y (b+t) (w-(j:Int)) := by
  have cent (i : Nat) (hi : i ≤ n) : x (a+i) z=y (b+i) w := by
    by_cases he : i=n
    · rwa [he]
    · exact ((symbol_spec _ _ _ _).1 (word i (by omega))).1
  have pair (k i : Nat) (hi : k+i+1 ≤ n) :
      x (a+i) (z-(k:Int)) = y (b+i) (w-(k:Int)) ∧
      x (a+i) (z-(k:Int)-1) = y (b+i) (w-(k:Int)-1) := by
    induction k generalizing i with
    | zero =>
      change x (a+i) z=y (b+i) w ∧ x (a+i) (z-1)=y (b+i) (w-1)
      have o := ((symbol_spec _ _ _ _).1 (word i (by omega))).2
      refine ⟨cent i (by omega),?_⟩
      rw [west x lx (a+i) z, west y ly (b+i) w, o]
      have c := cent (i+1) (by omega)
      simpa only [Nat.add_succ] using congrArg (fun v => v ^^ (y (b+i) w || y (b+i) (w+1))) c
    | succ k ih =>
      obtain ⟨here,prev⟩ := ih i (by omega)
      have next := (ih (i+1) (by omega)).2
      rw [show z-((k+1:Nat):Int)=z-(k:Int)-1 by omega,
        show w-((k+1:Nat):Int)=w-(k:Int)-1 by omega]
      refine ⟨prev,?_⟩
      rw [west x lx (a+i) (z-(k:Int)-1), west y ly (b+i) (w-(k:Int)-1),
        show z-(k:Int)-1+1=z-(k:Int) by omega, show w-(k:Int)-1+1=w-(k:Int) by omega,
        here,prev]
      simpa only [Nat.add_succ] using congrArg
        (fun v => v ^^ (y (b+i) (w-(k:Int)-1) || y (b+i) (w-(k:Int)))) next
  cases j with
  | zero => change x (a+t) z=y (b+t) w; exact cent t (by omega)
  | succ k =>
    rw [show z-((k+1:Nat):Int)=z-(k:Int)-1 by omega,
        show w-((k+1:Nat):Int)=w-(k:Int)-1 by omega]
    exact (pair k t (by omega)).2

/-- An eastern black with a white center persists; once a black center
follows this observation, the same eastern site changes to white. -/
theorem forbidden : ∀ b e f nextCenter nextEast beyond : Bool,
    let next := tick b e f
    (symbol b e = .whiteOn → symbol nextCenter next ≠ .whiteOff) ∧
    (symbol b e = .whiteOn → symbol nextCenter next = .black →
      symbol nextEast (tick nextCenter next beyond) ≠ .whiteOn) := by decide

end Rule30LeftDecoder
#print axioms Rule30LeftDecoder.symbol_spec
#print axioms Rule30LeftDecoder.triangle
#print axioms Rule30LeftDecoder.forbidden
