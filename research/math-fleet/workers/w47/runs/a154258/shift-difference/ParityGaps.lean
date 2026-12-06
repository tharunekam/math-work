module
public import ParityGapReduction
public import ParityGapData
public import Mathlib.Data.Nat.Prime.Defs
@[expose] public section

namespace A154258.ParityGaps
open ShiftDifference
open ParityGapReduction
open ParityGapData

def AttainedAt (p d : Nat) : Prop :=
  ∃ s t b u, Eligible s t ∧ Eligible b u ∧ shift s t%2=p ∧ shift s t+d=shift b u

private theorem pair_eq (n : Nat) : GapRectangle98.pair n = (Nat.fib n,Nat.fib (n+1)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [GapRectangle98.pair,ih]
    change (Nat.fib (n+1),Nat.fib n+Nat.fib (n+1)) = (Nat.fib (n+1),Nat.fib (n+2))
    rw [Nat.fib_add_two]

private theorem rect_value (s t : Nat) : GapRectangle98.value s t=shift s t := by
  simp only [GapRectangle98.value,pair_eq,shift]

private theorem rect_eligible (s t : Nat) : GapRectangle98.eligible s t ↔ Eligible s t := by
  simp only [GapRectangle98.eligible,Eligible,pair_eq,Nat.odd_iff]

private theorem shift_parity (s t : Nat) :
    shift s t%2=((Sig s t).1+(Sig s t).2)%2 := by
  have sq : Nat.fib t^2%2 = Nat.fib t%2 := by
    rw [pow_two,Nat.mul_mod]
    by_cases h : Nat.fib t%2=0
    · simp [h]
    · have one : Nat.fib t%2=1 := by omega
      simp [one]
  change (Nat.fib s + Nat.fib t^2)%2 = (Nat.fib s%2 + Nat.fib t%2)%2
  rw [Nat.add_mod,sq]


private theorem nonfib {p : Nat} (j : Nat) : distance p≠Nat.fib j := by
  have nine : Nat.fib 9=34 := by decide
  have ten : Nat.fib 10=55 := by decide
  by_cases hj : j≤9
  · have h := Nat.fib_mono hj
    unfold distance; split <;> omega
  · have h := Nat.fib_mono (show 10≤j by omega)
    unfold distance; split <;> omega

theorem missing {p : Nat} (hp : p≤1) : ¬AttainedAt p (distance p) := by
  rintro ⟨s,t,b,u,hs,hb,lo,eq⟩
  have positive : 0<distance p := by unfold distance; split <;> decide
  have bound : distance p≤48 := by unfold distance; split <;> decide
  obtain ⟨x,y,z,w,hx,hz,first,_,e⟩ :=
    reduce 13 48 (distance p) s t b u (by decide) (by decide) positive bound
      nonfib hs hb eq
  have low : shift x y%2=p := by simpa only [shift_parity,first] using lo
  have high : shift z w%2=p := by
    have evenD : distance p % 2 = 0 := by unfold distance; split <;> decide
    calc
      shift z w % 2 = (shift x y + distance p) % 2 := congrArg (· % 2) e.symm
      _ = p := by
        rw [Nat.add_mod,low,evenD,Nat.add_zero,Nat.mod_eq_of_lt (by omega : p<2)]
  apply separates hp hx.2.1 hx.2.2 hz.2.1 hz.2.2
    ((rect_eligible x y).mpr hx.1) ((rect_eligible z w).mpr hz.1)
    (by simpa only [rect_value] using low) (by simpa only [rect_value] using high)
  simpa only [rect_value] using e

theorem all_below {p d : Nat} (hp : p≤1) (hd : 0<d) (hlt : d<distance p) :
    AttainedAt p d := by
  obtain ⟨s,t,b,u,hs,hb,lo,e⟩ := shorter hp hd hlt
  exact ⟨s,t,b,u,(rect_eligible s t).mp hs,(rect_eligible b u).mp hb,
    by simpa only [rect_value] using lo,by simpa only [rect_value] using e⟩

def ShareAtParity (e d : Nat) : Prop :=
  ∃ n p s t b u : Nat, n%2=e ∧ p.Prime ∧ Odd p ∧ Eligible s t ∧ Eligible b u ∧
    p+shift s t=n ∧ p+shift b u=n+d

theorem share_iff {e d : Nat} (he : e≤1) :
    ShareAtParity e d ↔ AttainedAt (1-e) d := by
  constructor
  · rintro ⟨n,p,s,t,b,u,col,_,odd,hs,hb,h1,h2⟩
    have hmod := Nat.odd_iff.mp odd
    refine ⟨s,t,b,u,hs,hb,?_,by omega⟩
    omega
  · rintro ⟨s,t,b,u,hs,hb,col,h⟩
    exact ⟨3+shift s t,3,s,t,b,u,by omega,by decide,⟨1,rfl⟩,hs,hb,rfl,by omega⟩

theorem least_disjoint {e : Nat} (he : e≤1) :
    IsLeast {d : Nat | 0<d ∧ ¬ShareAtParity e d} (distance (1-e)) := by
  have hp : 1-e≤1 := by omega
  have pos : 0<distance (1-e) := by unfold distance; split <;> decide
  refine ⟨⟨pos,fun h => missing hp ((share_iff he).mp h)⟩,?_⟩
  intro d h
  obtain ⟨hd,hm⟩ := h
  by_contra! hlt
  exact hm ((share_iff he).mpr (all_below hp hd hlt))

theorem even_inputs : IsLeast {d : Nat | 0<d ∧ ¬ShareAtParity 0 d} 46 :=
  least_disjoint (e:=0) (by decide)

theorem odd_inputs : IsLeast {d : Nat | 0<d ∧ ¬ShareAtParity 1 d} 48 :=
  least_disjoint (e:=1) (by decide)

#print axioms even_inputs
#print axioms odd_inputs
end A154258.ParityGaps
