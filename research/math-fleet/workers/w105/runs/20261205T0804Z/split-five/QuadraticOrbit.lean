import SplitFive

/-! Multiplication by D in the form x² + D y² and its Sun representations. -/

namespace A308734QuadraticOrbit

def Smooth (p x : Nat) : Prop := ∃ a b : Nat, x = 2^a * p^b

private theorem smooth_mul {p x y : Nat} (hx : Smooth p x) (hy : Smooth p y) :
    Smooth p (x*y) := by
  obtain ⟨a,b,rfl⟩ := hx
  obtain ⟨c,d,rfl⟩ := hy
  exact ⟨a+c, b+d, by rw [Nat.pow_add, Nat.pow_add]; ac_rfl⟩

/-- Some coordinate of the binary quadratic form is p-smooth relative to 2. -/
def Orbit (p D n : Nat) : Prop :=
  ∃ x y : Nat, n = x^2 + D*y^2 ∧ (Smooth p x ∨ Smooth p y)

theorem closed_pow {p D n : Nat} (hd : Smooth p D) (h : Orbit p D n) (j : Nat) :
    Orbit p D (D^j*n) := by
  induction j with
  | zero => simpa using h
  | succ j ih =>
    obtain ⟨x, y, eq, hs⟩ := ih
    refine ⟨D*y, x, ?_, ?_⟩
    · rw [Nat.pow_succ, Nat.mul_comm (D^j) D, Nat.mul_assoc, eq]
      grind
    · exact hs.elim Or.inr (fun hy => Or.inl (smooth_mul hd hy))

theorem ternary {p D n R S : Nat} (hD : D = R^2 + S^2)
    (hR : Smooth p R) (h : Orbit p D n) :
    ∃ a b u v : Nat, n = (2^a*p^b)^2 + u^2 + v^2 := by
  obtain ⟨x, y, hn, hx | hy⟩ := h
  · obtain ⟨a,b,ex⟩ := hx
    refine ⟨a,b,R*y,S*y,?_⟩
    rw [hn, ex, hD]
    grind
  · obtain ⟨a,b,ex⟩ := smooth_mul hR hy
    refine ⟨a,b,x,S*y,?_⟩
    rw [hn, hD, ← ex]
    grind

/-- The admissible first square may be fixed arbitrarily throughout the orbit. -/
theorem five_orbit {D R S x y : Nat} (hD : Smooth 5 D) (hR : Smooth 5 R)
    (eq : D = R^2 + S^2) (hs : Smooth 5 x ∨ Smooth 5 y) (a b j : Nat) :
    A308734SplitFive.Represented ((2^a*3^b)^2 + D^j * (x^2 + D*y^2)) := by
  obtain ⟨c,d,u,v,h⟩ := ternary eq hR (closed_pow hD ⟨x,y,rfl,hs⟩ j)
  exact ⟨a,b,c,d,u,v,by omega⟩

/-- Swapping the roles gives the matching statement for the other smooth root. -/
theorem three_orbit {D R S x y : Nat} (hD : Smooth 3 D) (hR : Smooth 3 R)
    (eq : D = R^2 + S^2) (hs : Smooth 3 x ∨ Smooth 3 y) (c d j : Nat) :
    A308734SplitFive.Represented ((2^c*5^d)^2 + D^j * (x^2 + D*y^2)) := by
  obtain ⟨a,b,u,v,h⟩ := ternary eq hR (closed_pow hD ⟨x,y,rfl,hs⟩ j)
  exact ⟨a,b,c,d,u,v,by omega⟩

#print axioms five_orbit
#print axioms three_orbit

end A308734QuadraticOrbit
