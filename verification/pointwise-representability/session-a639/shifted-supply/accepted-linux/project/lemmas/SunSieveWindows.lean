prelude
import lemmas.SunSieveCapacity

namespace SunSieveWindows

private def clearsThree (r : Nat) : Prop := ¬3∣r ∨ (9∣r ∧ ¬27∣r)

private def choices : List (Fin 9 × Fin 9) :=
  [(0,1), (3,6), (0,1), (0,1), (5,8), (0,1), (0,1), (1,4), (0,1), (0,1), (0,3), (0,1), (0,1), (2,5), (0,1), (0,1), (1,7), (0,1), (0,1), (0,6), (0,1), (0,1), (2,8), (0,1), (0,1), (4,7), (0,1)]

private theorem three_digits (n : Nat) :
    ∃ d₁ d₂ : Fin 9, d₁.val<d₂.val ∧ ∀ d : Fin 9, d=d₁ ∨ d=d₂ →
      ∀ r : Nat, (r+25^d.val)%27=n%27 → clearsThree r := by
  let pick (t : Fin 27) := choices[t.val]?.getD (0,1)
  have cert : ∀ t : Fin 27, (pick t).1.val < (pick t).2.val ∧
      ∀ d : Fin 9, d=(pick t).1 ∨ d=(pick t).2 →
      ∀ x : Fin 27, (x.val+25^d.val)%27=t.val →
        x.val%3≠0 ∨ (x.val%9=0 ∧ x.val≠0) := by decide +kernel
  let t : Fin 27 := ⟨n%27,Nat.mod_lt _ (by decide)⟩
  let a := (pick t).1
  let b := (pick t).2
  obtain ⟨hab,good⟩ := cert t
  refine ⟨a,b,hab,?_⟩
  intro d hd r he
  have h := good d hd ⟨r%27,Nat.mod_lt _ (by decide)⟩ (by simpa using he)
  simp only [Nat.mod_mod_of_dvd _ (by decide : 3∣27), Nat.mod_mod_of_dvd _ (by decide : 9∣27)] at h
  simpa [clearsThree,Nat.dvd_iff_mod_eq_zero] using h

/-- A residual clears the valuation test at 3 and has no prime divisor
from the rest of the inert list through 59. -/
def Survives (r : Nat) : Prop :=
  (¬3∣r ∨ (9∣r ∧ ¬27∣r)) ∧ ∀ pc ∈ primeCaps, ¬ pc.1 ∣ r

/-- Two columns survive in every 42 by 9 aligned exponent rectangle that
fits below the fixed input. The first exponent can depend on the column. -/
theorem two_columns {n A D : Nat} (hsize : 9^(A+43)+25^(9*D+8) < n) :
    ∃ d₁ d₂ : Fin 9, d₁.val<d₂.val ∧ ∀ d : Fin 9, d=d₁ ∨ d=d₂ →
      ∃ i : Fin 42, let r := n-(9^(A+2+i.val)+25^(9*D+d.val))
                    0 < r ∧ Survives r := by
  obtain ⟨a,b,hab,hthree⟩ := three_digits n
  refine ⟨a,b,hab,?_⟩
  intro d hd
  obtain ⟨i,hi,hfree⟩ := escape_window (n-25^(9*D+d.val)) (A+2)
  refine ⟨⟨i,hi⟩,?_⟩
  let u := 9^(A+2+i)
  let v := 25^(9*D+d.val)
  let r := n-(u+v)
  have h₁ : u ≤ 9^(A+43) := Nat.pow_le_pow_right (by decide) (by omega)
  have h₂ : v ≤ 25^(9*D+8) := Nat.pow_le_pow_right (by decide) (by have := d.isLt; omega)
  have hn : n=r+v+u := by dsimp [r]; omega
  have hr : 0<r := by omega
  change 0<r ∧ Survives r
  refine ⟨hr,?_,?_⟩
  · apply hthree d hd r
    have vmod : v%27=25^d.val%27 := by
      dsimp [v]
      rw [Nat.pow_add,Nat.pow_mul,Nat.mul_mod,Nat.pow_mod (25^9),
        show 25^9%27=1 by decide,Nat.one_pow]
      simp
    have u0 : u%27=0 := by
      have fac : u=81*9^(A+i) := by dsimp [u]; rw [show A+2+i=2+(A+i) by omega,Nat.pow_add]
      rw [fac,Nat.mul_mod]
      simp
    conv => rhs; rw [hn,Nat.add_mod,u0,Nat.add_zero,Nat.mod_mod,Nat.add_mod, vmod, ← Nat.add_mod]
  · intro pc hpc hp
    apply hfree pc hpc
    change u%pc.1=(n-v)%pc.1
    have eq : n-v=u+r := calc
      n-v = (r+v+u)-v := congrArg (fun k => k-v) hn
      _ = u+r := by rw [Nat.add_right_comm r v u,Nat.add_sub_cancel,Nat.add_comm]
    rw [eq,Nat.add_mod,Nat.mod_eq_zero_of_dvd hp,Nat.add_zero,Nat.mod_mod]

#print axioms escape_window
#print axioms two_columns
end SunSieveWindows
