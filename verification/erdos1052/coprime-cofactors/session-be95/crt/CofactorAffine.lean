module
prelude
public import CofactorCRT
public import Init.Data.Nat.Dvd
public import Init.Data.List.Lemmas

@[expose] public section
namespace CofactorAffine

structure Form where
  family : Nat
  offset : Nat
  slope : Nat
  slope_pos : 0 < slope

private theorem affine_zero {s d : Nat} (hs : 0 < s) (hd : 0 < d)
    (cop : s.Coprime d) (a : Nat) : ∃ j, d ∣ a+s*j := by
  obtain ⟨x,xs,xd⟩ := CofactorCRT.solve s d a 0 hs hd cop
  have divx : d∣x := Nat.dvd_of_mod_eq_zero (by simpa using xd)
  have da : a ≤ d*a := by simpa only [Nat.one_mul] using Nat.mul_le_mul_right a hd
  let j := x/s + d*a - a/s
  have small : a/s ≤ x/s + d*a := Nat.le_trans (Nat.div_le_self a s) (Nat.le_trans da (Nat.le_add_left ..))
  have je : j + a/s = x/s + d*a := Nat.sub_add_cancel small
  have eqx := Nat.div_add_mod x s
  have eqa := Nat.div_add_mod a s
  have eqj := congrArg (fun t => s*t) je
  simp only [Nat.mul_add] at eqj
  have sum : a+s*j=x+s*(d*a) := by omega
  refine ⟨j,?_⟩
  rw [sum]
  exact Nat.dvd_add divx (Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_right d a) s)

/-- One arithmetic progression of indices enforces every exclusion in a finite family of
affine forms with independent offsets, positive slopes and exclusion predicates. -/
theorem simultaneous (P : Nat → Nat → Prop)
    (fresh : ∀ k M : Nat, 0 < M → ∃ d : Nat, 0<d ∧ d.Coprime M ∧ ∀ t, d∣t → P k t)
    (forms : List Form) :
    ∃ R C : Nat, 0<C ∧ ∀ i f, f ∈ forms → P f.family (f.offset+f.slope*(R+C*i)) := by
  induction forms with
  | nil => exact ⟨0,1,by decide,by simp⟩
  | cons f fs ih =>
    obtain ⟨R,C,hC,old⟩ := ih
    obtain ⟨d,hd,cop,excluded⟩ := fresh f.family (f.slope*C) (Nat.mul_pos f.slope_pos hC)
    obtain ⟨t,hit⟩ := affine_zero (Nat.mul_pos f.slope_pos hC) hd cop.symm (f.offset+f.slope*R)
    refine ⟨R+C*t,C*d,Nat.mul_pos hC hd,?_⟩
    intro i g mem
    have refines : R+C*t+(C*d)*i = R+C*(t+d*i) := by rw [Nat.mul_add,← Nat.mul_assoc,Nat.add_assoc]
    rcases List.mem_cons.mp mem with eq | tail
    · subst g
      apply excluded
      rw [refines]
      have expand : f.offset+f.slope*(R+C*(t+d*i)) =
          (f.offset+f.slope*R+(f.slope*C)*t)+(f.slope*C)*(d*i) := by
        simp only [Nat.mul_add,Nat.mul_assoc,Nat.add_assoc]
      rw [expand]
      exact Nat.dvd_add hit (Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_right d i) _)
    · exact refines ▸ old (t+d*i) g tail

theorem arbitrarily_late (P : Nat → Nat → Prop)
    (fresh : ∀ k M : Nat, 0 < M → ∃ d : Nat, 0<d ∧ d.Coprime M ∧ ∀ t, d∣t → P k t)
    (forms : List Form) (B : Nat) :
    ∃ j, B<j ∧ ∀ f ∈ forms, P f.family (f.offset+f.slope*j) := by
  obtain ⟨R,C,hC,all⟩ := simultaneous P fresh forms
  refine ⟨R+C*(B+1),?_,all (B+1)⟩
  have bound := Nat.mul_le_mul_right (B+1) hC
  simp only [Nat.one_mul] at bound
  omega
end CofactorAffine
