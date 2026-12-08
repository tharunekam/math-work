prelude
import lemmas.SunSieveWindows
import Init.Data.Int.Pow

namespace SunParitySieve
open SunSieveWindows

private def clearsThree (r : Nat) : Prop := ¬3∣r ∨ (9∣r ∧ ¬27∣r)

private def choicesOne : List (Fin 9 × Fin 9) :=
  [(0,1), (3,6), (0,1), (0,1), (5,8), (0,1), (0,1), (1,4), (0,1), (0,1), (0,3), (0,1), (0,1), (2,5), (0,1), (0,1), (1,7), (0,1), (0,1), (0,6), (0,1), (0,1), (2,8), (0,1), (0,1), (4,7), (0,1)]

private def choicesFour : List (Fin 9 × Fin 9) :=
  [(0,1), (1,4), (0,1), (0,1), (3,6), (0,1), (0,1), (2,8), (0,1), (0,1), (1,7), (0,1), (0,1), (0,3), (0,1), (0,1), (5,8), (0,1), (0,1), (4,7), (0,1), (0,1), (0,6), (0,1), (0,1), (2,5), (0,1)]

private theorem three_digits (n B : Nat) (hB : B=1 ∨ B=4) :
    ∃ d₁ d₂ : Fin 9, d₁.val<d₂.val ∧ ∀ d : Fin 9, d=d₁ ∨ d=d₂ →
      ∀ r : Nat, (r+B*25^d.val)%27=n%27 → clearsThree r := by
  let pick (t : Fin 27) := (if B=1 then choicesOne else choicesFour)[t.val]?.getD (0,1)
  have cert : ∀ t : Fin 27, (pick t).1.val < (pick t).2.val ∧
      ∀ d : Fin 9, d=(pick t).1 ∨ d=(pick t).2 →
      ∀ x : Fin 27, (x.val+B*25^d.val)%27=t.val →
        x.val%3≠0 ∨ (x.val%9=0 ∧ x.val≠0) := by rcases hB with rfl|rfl <;> decide +kernel
  let t : Fin 27 := ⟨n%27,Nat.mod_lt _ (by decide)⟩
  let a := (pick t).1
  let b := (pick t).2
  obtain ⟨hab,good⟩ := cert t
  refine ⟨a,b,hab,?_⟩
  intro d hd r he
  have h := good d hd ⟨r%27,Nat.mod_lt _ (by decide)⟩ (by simpa using he)
  simp only [Nat.mod_mod_of_dvd _ (by decide : 3∣27), Nat.mod_mod_of_dvd _ (by decide : 9∣27)] at h
  simpa [clearsThree,Nat.dvd_iff_mod_eq_zero] using h


private theorem scaled_escape (n a start : Nat) (ha : a=1 ∨ a=4) :
    ∃ i < 42, ∀ pc ∈ primeCaps, (a*9^(start+i))%pc.1 ≠ n%pc.1 := by
  let inv := if a=1 then 1 else 93285349831
  have valid : primeCaps.all (fun pc => decide (1<pc.1) && (a*inv % pc.1 == 1))=true := by
    rcases ha with rfl|rfl <;> decide +kernel
  obtain ⟨i,hi,hfree⟩ := escape_window (n*inv) start
  refine ⟨i,hi,?_⟩
  intro pc hpc he
  apply hfree pc hpc
  have hunit := beq_iff_eq.mp (Bool.and_eq_true_iff.mp (List.all_eq_true.mp valid pc hpc)).2
  have eqn : ((a*9^(start+i))*inv)%pc.1=(n*inv)%pc.1 := by
    rw [Nat.mul_mod,he,←Nat.mul_mod]
  have hrew : (a*9^(start+i))*inv=(a*inv)*9^(start+i) := Nat.mul_right_comm _ _ _
  rw [hrew,Nat.mul_mod,hunit,Nat.one_mul,Nat.mod_mod] at eqn
  exact eqn

theorem two_columns {n A D a B : Nat} (ha : a=1 ∨ a=4) (hB : B=1 ∨ B=4)
    (hsize : a*9^(A+43)+B*25^(9*D+8)<n) :
    ∃ d₁ d₂ : Fin 9, d₁.val<d₂.val ∧ ∀ d : Fin 9, d=d₁ ∨ d=d₂ →
      ∃ i : Fin 42, let r := n-(a*9^(A+2+i.val)+B*25^(9*D+d.val))
                    0 < r ∧ Survives r := by
  obtain ⟨j,k,hjk,hthree⟩ := three_digits n B hB
  refine ⟨j,k,hjk,?_⟩
  intro d hd
  obtain ⟨i,hi,hfree⟩ := scaled_escape (n-B*25^(9*D+d.val)) a (A+2) ha
  refine ⟨⟨i,hi⟩,?_⟩
  let u := a*9^(A+2+i)
  let v := B*25^(9*D+d.val)
  let r := n-(u+v)
  have h₁ : u ≤ a*9^(A+43) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
  have h₂ : v ≤ B*25^(9*D+8) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by have := d.isLt; omega))
  have hn : n=r+v+u := by dsimp [r]; omega
  have hr : 0<r := by dsimp [r]; omega
  change 0<r ∧ Survives r
  refine ⟨hr,?_,?_⟩
  · apply hthree d hd r
    have vp : 25^(9*D+d.val)%27=25^d.val%27 := by
      rw [Nat.pow_add,Nat.pow_mul,Nat.mul_mod,Nat.pow_mod (25^9),
        show 25^9%27=1 by decide,Nat.one_pow]
      simp
    have vmod : v%27=(B*25^d.val)%27 := by
      dsimp [v]
      rw [Nat.mul_mod,vp,←Nat.mul_mod]
    have p0 : 9^(A+2+i)%27=0 := by
      rw [show A+2+i=2+(A+i) by omega,Nat.pow_add,Nat.mul_mod]
      simp
    have u0 : u%27=0 := by simp [u,Nat.mul_mod,p0]
    conv => rhs; rw [hn,Nat.add_mod,u0,Nat.add_zero,Nat.mod_mod,Nat.add_mod,vmod,←Nat.add_mod]
  · intro pc hpc hp
    apply hfree pc hpc
    change u%pc.1=(n-v)%pc.1
    have eq : n-v=u+r := by omega
    rw [eq,Nat.add_mod,Nat.mod_eq_zero_of_dvd hp,Nat.add_zero,Nat.mod_mod]

end SunParitySieve
