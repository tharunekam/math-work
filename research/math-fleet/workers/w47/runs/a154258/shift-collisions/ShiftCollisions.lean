module

public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.Tactic.Ring

public section
namespace A154258.ShiftCollisions

private theorem fib_lt_of_two {x y : Nat} (hx : 2 ≤ x) (hxy : x < y) :
    Nat.fib x < Nat.fib y := by
  obtain ⟨j,hj⟩ : ∃ j, x = j+2 := ⟨x-2,by omega⟩
  have h : Nat.fib (j+3) = Nat.fib (j+1)+Nat.fib (j+2) := Nat.fib_add_two
  have hp : 0 < Nat.fib (j+1) := Nat.fib_pos.mpr (by omega)
  have hs : Nat.fib x < Nat.fib (j+3) := by rw [hj]; omega
  exact lt_of_lt_of_le hs (Nat.fib_mono (by omega))

private theorem sq_lt {x y : Nat} (h : x < y) : x^2 < y^2 := by
  have h1 : x*x ≤ x*y := Nat.mul_le_mul_left x (Nat.le_of_lt h)
  have h2 : x*y < y*y := mul_lt_mul_of_pos_right h (by omega)
  simpa only [pow_two] using lt_of_le_of_lt h1 h2

private theorem fib_sq_inj {x y : Nat} (hx : 2 ≤ x) (hy : 2 ≤ y)
    (h : Nat.fib x^2 = Nat.fib y^2) : x=y := by
  rcases lt_trichotomy x y with hl | he | hg
  · have hh := sq_lt (fib_lt_of_two hx hl)
    omega
  · exact he
  · have hh := sq_lt (fib_lt_of_two hy hg)
    omega

/-- For larger square index at least six, all collisions of unrestricted
positive Fibonacci shifts have exactly the two indicated index patterns.
The parity filter and the finite indices below six are separate steps. -/
theorem classify_large (i s u v : Nat) (hs : 2 ≤ s) (hu : 2 ≤ u)
    (huv : u < i+6) (hsv : s < v)
    (hEq : Nat.fib s + Nat.fib (i+6)^2 = Nat.fib v + Nat.fib u^2) :
    (s=2*i+11 ∧ v=2*i+12 ∧ u=i+4) ∨
    (s=2*i+9 ∧ v=2*i+11 ∧ u=i+4) := by
  let a := Nat.fib (i+5)
  let b := Nat.fib (i+6)
  let c := Nat.fib (i+4)
  let d := Nat.fib (i+3)
  let e := Nat.fib (i+2)
  let f := Nat.fib (i+1)
  have hb : b=c+a := Nat.fib_add_two
  have ha : a=d+c := Nat.fib_add_two
  have hc : c=e+d := Nat.fib_add_two
  have hd : d=f+e := Nat.fib_add_two
  have hpa : 0<a := Nat.fib_pos.mpr (by omega)
  have hpc : 0<c := Nat.fib_pos.mpr (by omega)
  have hpd : 0<d := Nat.fib_pos.mpr (by omega)
  have hpe : 0<e := Nat.fib_pos.mpr (by omega)
  have hpf : 0<f := Nat.fib_pos.mpr (by omega)
  have hsa : 0<a^2 := Nat.pow_pos hpa
  have hsd : 0<d^2 := Nat.pow_pos hpd
  have hpae : 0<a*e := Nat.mul_pos hpa hpe
  have hpcf : 0<c*f := Nat.mul_pos hpc hpf
  have hps : 0<Nat.fib s := Nat.fib_pos.mpr (by omega)
  have h11 : Nat.fib (2*i+11)=b^2+a^2 := by
    rw [show 2*i+11=2*(i+5)+1 by omega]
    exact Nat.fib_two_mul_add_one (i+5)
  have h10 : Nat.fib (2*i+10)=a*(2*c+a) := by
    rw [show 2*i+10=2*(i+4)+2 by omega]
    exact Nat.fib_two_mul_add_two (i+4)
  have h9 : Nat.fib (2*i+9)=a^2+c^2 := by
    rw [show 2*i+9=2*(i+4)+1 by omega]
    exact Nat.fib_two_mul_add_one (i+4)
  have h8 : Nat.fib (2*i+8)=c*(2*d+c) := by
    rw [show 2*i+8=2*(i+3)+2 by omega]
    exact Nat.fib_two_mul_add_two (i+3)
  have h7 : Nat.fib (2*i+7)=c^2+d^2 := by
    rw [show 2*i+7=2*(i+3)+1 by omega]
    exact Nat.fib_two_mul_add_one (i+3)
  have h12 : Nat.fib (2*i+12)=Nat.fib (2*i+10)+Nat.fib (2*i+11) := by
    have hh : Nat.fib (2*i+10+2)=Nat.fib (2*i+10)+Nat.fib (2*i+10+1) :=
      Nat.fib_add_two
    rw [show 2*i+10+2=2*i+12 by omega,show 2*i+10+1=2*i+11 by omega] at hh
    exact hh
  have b10 : b^2=Nat.fib (2*i+10)+c^2 := by rw [h10,hb]; ring
  have a8 : a^2=Nat.fib (2*i+8)+d^2 := by rw [h8,ha]; ring
  have g1 : b^2=a^2+Nat.fib (2*i+9)+a*e := by rw [h9,hb,ha,hc]; ring
  have g2 : a^2=c^2+Nat.fib (2*i+7)+c*f := by rw [h7,ha,hc,hd]; ring
  have g3 : Nat.fib (2*i+10)=2*a^2+a*e := by rw [h10,ha,hc]; ring
  have up : Nat.fib u^2 ≤ a^2 :=
    Nat.pow_le_pow_left (Nat.fib_mono (by omega : u≤i+5)) 2
  change Nat.fib s+b^2=Nat.fib v+Nat.fib u^2 at hEq
  have vmax : v≤2*i+12 := by
    by_contra! h
    obtain ⟨j,hj⟩ : ∃ j, v=j+2 := ⟨v-2,by omega⟩
    have hv : Nat.fib v=Nat.fib j+Nat.fib (j+1) := by rw [hj,Nat.fib_add_two]
    have m1 := Nat.fib_mono (show s≤j+1 by omega)
    have m2 := Nat.fib_mono (show 2*i+11≤j by omega)
    omega
  have vmin : 2*i+10≤v := by
    by_contra! h
    have m := Nat.fib_mono (show v≤2*i+9 by omega)
    omega
  by_cases hV : v=2*i+12
  · rw [hV] at hEq
    have smax : s≤2*i+11 := by omega
    have smin : 2*i+11≤s := by
      by_contra! hh
      have m := Nat.fib_mono (show s≤2*i+10 by omega)
      omega
    have sE : s=2*i+11 := by omega
    rw [sE] at hEq
    have eq : Nat.fib u^2=Nat.fib (i+4)^2 := by
      change Nat.fib u^2=c^2
      omega
    exact Or.inl ⟨sE,hV,fib_sq_inj hu (by omega) eq⟩
  by_cases hW : v=2*i+11
  · rw [hW] at hEq
    have low : Nat.fib (2*i+8)<Nat.fib s := by omega
    have high : Nat.fib s<Nat.fib (2*i+10) := by omega
    have lo : 2*i+9≤s := by
      by_contra! hh
      exact (not_lt_of_ge (Nat.fib_mono (by omega : s≤2*i+8))) low
    have hi : s≤2*i+9 := by
      by_contra! hh
      exact (not_lt_of_ge (Nat.fib_mono (by omega : 2*i+10≤s))) high
    have sE : s=2*i+9 := by omega
    rw [sE] at hEq
    have eq : Nat.fib u^2=Nat.fib (i+4)^2 := by
      change Nat.fib u^2=c^2
      omega
    exact Or.inr ⟨sE,hW,fib_sq_inj hu (by omega) eq⟩
  have hZ : v=2*i+10 := by omega
  rw [hZ] at hEq
  have uE : u=i+5 := by
    by_contra hh
    have m : Nat.fib u^2≤c^2 :=
      Nat.pow_le_pow_left (Nat.fib_mono (by omega : u≤i+4)) 2
    omega
  rw [uE] at hEq
  change Nat.fib s+b^2=Nat.fib (2*i+10)+a^2 at hEq
  have hcgt : d^2<c^2 := sq_lt (fib_lt_of_two (by omega : 2≤i+3) (by omega : i+3<i+4))
  have low : Nat.fib (2*i+7)<Nat.fib s := by omega
  have high : Nat.fib s<Nat.fib (2*i+8) := by omega
  by_cases ss : s≤2*i+7
  · exact False.elim ((not_lt_of_ge (Nat.fib_mono ss)) low)
  · exact False.elim ((not_lt_of_ge (Nat.fib_mono (by omega : 2*i+8≤s))) high)

end A154258.ShiftCollisions
#print axioms A154258.ShiftCollisions.classify_large
