module
prelude
public import CofactorCRT
public import Init.Data.Nat.Lemmas
public import Init.Data.Int.Pow

@[expose] public section
namespace CofactorCovering

private theorem refine_mod {a b c m : Nat} (h : a%c=b%c) (dvd : m ∣ c) : a%m=b%m := by
  calc a%m=(a%c)%m := (Nat.mod_mod_of_dvd a dvd).symm
       _=(b%c)%m := congrArg (fun u : Nat => u%m) h
       _=b%m := Nat.mod_mod_of_dvd b dvd

private theorem blocks (P : Nat → Prop)
    (fresh : ∀ C, 0<C → ∃ d, 0<d ∧ Nat.Coprime d C ∧ P d)
    (a s : Nat) (hs : 0<s) (length : Nat) :
    ∃ C R, 0<C ∧ s∣C ∧ R%s=a%s ∧ ∀ x : Nat, x%C=R%C →
      ∀ i : Nat, i < length → ∃ d, P d ∧ d∣x+s*i := by
  induction length with
  | zero => exact ⟨s,a,hs,Nat.dvd_refl _,rfl,by simp⟩
  | succ l ih =>
    obtain ⟨C,R,hC,sc,ra,block⟩ := ih
    obtain ⟨d,hd,co,good⟩ := fresh C hC
    let w := s*l
    obtain ⟨S,hc,hr⟩ := CofactorCRT.solve C d R ((d-1)*w) hC hd co.symm
    have cc : C ∣ C*d := Nat.dvd_mul_right _ _
    have dd : d ∣ C*d := Nat.dvd_mul_left _ _
    refine ⟨C*d,S,Nat.mul_pos hC hd,Nat.dvd_trans sc cc,(refine_mod hc sc).trans ra,?_⟩
    intro x hx i hi
    by_cases earlier : i<l
    · exact block x ((refine_mod hx cc).trans hc) i earlier
    · have eq : i=l := by omega
      subst i
      refine ⟨d,good,Nat.dvd_of_mod_eq_zero ?_⟩
      change (x+w)%d=0
      have hxr := (refine_mod hx dd).trans hr
      have h := congrArg (fun a : Nat => (a+w%d)%d) hxr
      change (x%d+w%d)%d=(((d-1)*w)%d+w%d)%d at h
      rw [← Nat.add_mod,← Nat.add_mod] at h
      rw [h,show (d-1)*w+w=d*w by
        calc (d-1)*w+w = ((d-1)+1)*w := by rw [Nat.add_mul,Nat.one_mul]
             _ = d*w := by rw [Nat.sub_add_cancel hd], Nat.mul_mod_right]

/-- Every progression with positive step contains arbitrarily late blocks covered by a
family admitting a positive member coprime to each prescribed positive modulus. -/
theorem arbitrary_blocks (P : Nat → Prop)
    (fresh : ∀ C, 0<C → ∃ d, 0<d ∧ Nat.Coprime d C ∧ P d)
    (a s length B : Nat) (hs : 0<s) :
    ∃ j, B<j ∧ ∀ i : Nat, i < length → ∃ d, P d ∧ d∣a+s*(j+i) := by
  obtain ⟨C,R,hC,sc,ra,block⟩ := blocks P fresh a s hs length
  let T := a+s*B+1
  let x := R+C*T
  have hx : x%C=R%C := Nat.add_mul_mod_self_left ..
  have residue := (refine_mod hx sc).trans ra
  have lower : T ≤ C*T := by simpa only [Nat.one_mul] using Nat.mul_le_mul_right T hC
  have far : a+s*B<x := by change a+s*B<R+C*(a+s*B+1); change a+s*B+1≤C*(a+s*B+1) at lower; omega
  let j := x/s-a/s
  have mono : a/s≤x/s := Nat.div_le_div_right (by omega)
  have eq : a+s*j=x := by
    have ea := Nat.div_add_mod a s
    have ex := Nat.div_add_mod x s
    rw [residue] at ex
    have hj : j+a/s=x/s := Nat.sub_add_cancel mono
    rw [← hj,Nat.mul_add] at ex
    omega
  have hj : B<j := by
    by_cases le : j≤B
    · have := Nat.mul_le_mul_left s le
      omega
    · omega
  refine ⟨j,hj,?_⟩
  intro i hi
  obtain ⟨d,hd,hdiv⟩ := block x hx i hi
  exact ⟨d,hd,by rwa [Nat.mul_add,← Nat.add_assoc,eq]⟩
end CofactorCovering
