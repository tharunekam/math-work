import Mathlib

namespace Erdos132.SingletonAngularClass

/-- The separated Gram equations force the two possible projection magnitudes. -/
theorem projection_swap {K : Type*} [Field K] (a b u v : K)
    (hp : u*v=a*b) (hs : u^2+v^2=a^2+b^2) :
    (u^2-a^2)*(u^2-b^2)=0 := by
  have hp2 : u^2*v^2=a^2*b^2 := by
    calc
      u^2*v^2 = (u*v)^2 := by ring
      _ = (a*b)^2 := by rw [hp]
      _ = a^2*b^2 := by ring
  linear_combination u^2*hs-hp2

/-- Two affine index expressions cannot collide at large t unless both
coefficients coincide. -/
theorem index_injective (a b c d t : ℤ)
    (ht : 5≤t) (hb : -2≤b ∧ b≤2) (hd : -2≤d ∧ d≤2)
    (he : a*t+b=c*t+d) : a=c ∧ b=d := by
  have hm : (a-c)*t=d-b := by linarith
  have h : a=c := by
    by_contra hn
    rcases lt_or_gt_of_ne hn with hlt|hgt
    · have hh : a-c≤ -1 := by omega
      have hh' := mul_le_mul_of_nonneg_right hh (show 0≤t by omega)
      nlinarith
    · have hh : 1≤a-c := by omega
      have hh' := mul_le_mul_of_nonneg_right hh (show 0≤t by omega)
      nlinarith
  subst c
  exact ⟨rfl, by linarith⟩

abbrev P := ℤ × ℤ × Bool

def nbr (t : ℤ) (p : P) : List P :=
  [(p.1,p.2.1-1,p.2.2), (p.1,p.2.1+1,p.2.2),
   (p.1,p.2.1,!p.2.2),
   (p.1-1,p.2.1-t,p.2.2),(p.1-1,p.2.1+t,p.2.2),
   (p.1+1,p.2.1-t,p.2.2),(p.1+1,p.2.1+t,p.2.2),
   (p.1-2,p.2.1,!p.2.2),(p.1+2,p.2.1,!p.2.2)]

def origin : P := (0,0,true)

def anchor (t : ℤ) (i : Fin 9) : P := (nbr t origin)[i.val]!

set_option maxHeartbeats 0 in
theorem finite_common_neighbors : ∀ (q : Fin 5) (i j : Fin 9),
    i≠j →
    ((nbr (q.val+1 : ℤ) (anchor (q.val+1 : ℤ) i)).filter
      (fun x => (nbr (q.val+1 : ℤ) (anchor (q.val+1 : ℤ) j)).contains x)).length ≤ 4 := by
  decide

abbrev HexP := ZMod 6 × ℤ

def hexNbr (p : HexP) : List HexP :=
  [(p.1+1,p.2),(p.1-1,p.2),(p.1+3,p.2),(p.1,p.2+1),(p.1,p.2-1)]

def hexAnchor (i : Fin 5) : HexP := (hexNbr (0,0))[i.val]!

set_option maxHeartbeats 0 in
theorem hex_common_neighbors : ∀ i j : Fin 5, i≠j →
    ((hexNbr (hexAnchor i)).filter
      (fun x => (hexNbr (hexAnchor j)).contains x)).length ≤ 3 := by decide

/-- The local-to-global multiplicity transfer when all occurrences of a
label belong to the original local edge set. -/
theorem filter_transfer {E : Type*} [DecidableEq E]
    (S T : Finset E) (p : E → Prop) [DecidablePred p]
    (hST : S ⊆ T) (hlocal : ∀ e ∈ T, p e → e ∈ S) :
    T.filter p = S.filter p := by
  ext e
  simp only [Finset.mem_filter]
  constructor
  · intro h
    exact ⟨hlocal e h.1 h.2,h.2⟩
  · intro h
    exact ⟨hST h.1,h.2⟩

end Erdos132.SingletonAngularClass

#print axioms Erdos132.SingletonAngularClass.projection_swap
#print axioms Erdos132.SingletonAngularClass.index_injective
#print axioms Erdos132.SingletonAngularClass.finite_common_neighbors

#print axioms Erdos132.SingletonAngularClass.hex_common_neighbors
#print axioms Erdos132.SingletonAngularClass.filter_transfer
