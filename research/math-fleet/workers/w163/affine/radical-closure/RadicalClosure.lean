import Mathlib

namespace W163.RadicalClosure

variable {F V W : Type*} [Field F] [AddCommGroup V] [Module F V]
  [AddCommGroup W] [Module F W]

theorem kernel_span (L : V →ₗ[F] W) (S : Set V)
    (h : ∀ x ∈ S, L x = 0) :
    ∀ x ∈ Submodule.span F S, L x = 0 := by
  have h' : Submodule.span F S ≤ LinearMap.ker L := by
    apply Submodule.span_le.mpr
    intro x hx
    exact LinearMap.mem_ker.mpr (h x hx)
  intro x hx
  exact LinearMap.mem_ker.mp (h' hx)

theorem kernel_cube_complete (L : V →ₗ[F] W)
    (a b c d e f g h : V)
    (hs : a + b + c + d + e + f + g + h = 0)
    (ha : L a = 0) (hb : L b = 0) (hc : L c = 0)
    (hd : L d = 0) (he : L e = 0) (hf : L f = 0) (hg : L g = 0) :
    L h = 0 := by
  have hh := congrArg (fun v => L v) hs
  simpa only [map_add, map_zero, ha, hb, hc, hd, he, hf, hg, zero_add] using hh

def prod (a b : Bool) : Bool := a && b

def cubeParity (a b c d e f g h : Bool) : Bool :=
  prod a e ^^ prod (a ^^ b) (e ^^ f) ^^
  prod (a ^^ c) (e ^^ g) ^^ prod (a ^^ d) (e ^^ h) ^^
  prod (a ^^ b ^^ c) (e ^^ f ^^ g) ^^
  prod (a ^^ b ^^ d) (e ^^ f ^^ h) ^^
  prod (a ^^ c ^^ d) (e ^^ g ^^ h) ^^
  prod (a ^^ b ^^ c ^^ d) (e ^^ f ^^ g ^^ h)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem cube_parity : ∀ a b c d e f g h : Bool,
    cubeParity a b c d e f g h = false := by decide

#print axioms kernel_span
#print axioms kernel_cube_complete
#print axioms cube_parity

end W163.RadicalClosure
