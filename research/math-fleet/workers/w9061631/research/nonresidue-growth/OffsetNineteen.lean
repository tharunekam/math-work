import Mathlib

/-! A uniform obstruction for every divisor of (p+19)/20 in the canonical
Sierpiński exceptional progression. The seven classes of p are the exact
survivors of the modulus-19 mask 7558. -/

namespace Sierpinski.OffsetNineteen

def possible (p d : ℕ) : Bool :=
  match p with
  | 1 => [1,2,4,5,7,8,10,11,12].contains d
  | 2 => [1,2,4,5,8,10].contains d
  | 7 => [1,7,11].contains d
  | 8 => [1,2,4,8].contains d
  | 10 => [1,2,4,5,10,12].contains d
  | 11 => [1,7,11].contains d
  | 12 => [1,5,10,12].contains d
  | _ => false

def entry {R : Type*} [CommSemiring R] (d e : R) (i : Fin 12) : R :=
  match i.val with
  | 0 => 1 | 1 => 2 | 2 => 4
  | 3 => d | 4 => 2*d | 5 => 4*d
  | 6 => e | 7 => 2*e | 8 => 4*e
  | 9 => d*e | 10 => 2*(d*e) | _ => 4*(d*e)

def complementary (i : Fin 12) : Fin 12 := ⟨11-i.val,by omega⟩

theorem entry_dvd (d e : ℕ) (i : Fin 12) : entry d e i ∣ 4*(d*e) := by
  refine ⟨entry d e (complementary i),?_⟩
  fin_cases i <;> norm_num [entry,complementary] <;> ring

theorem cast_entry (d e : ℕ) (i : Fin 12) :
    ((entry (R := ℕ) d e i : ℕ) : ZMod 19) = entry (d : ZMod 19) (e : ZMod 19) i := by
  fin_cases i <;> simp [entry]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem checked_rows : ∀ p d e : ZMod 19, d*e=p →
    p.val ∈ ([1,2,7,8,10,11,12] : List ℕ) → possible p.val d.val = false →
    ∃ i j : Fin 12, entry d e i + entry d e j = 0 ∨
      entry d e i + p*entry d e j = 0 := by decide +kernel

/-- A failing table entry produces the original bounded, weighted divisor witness. -/
theorem registered_witness {p n d : ℕ} (heq : p+19=20*n) (hcap : 19 ≤ 2*p)
    (hp : p%19 ∈ ([1,2,7,8,10,11,12] : List ℕ)) (hdiv : d ∣ n)
    (hex : possible (p%19) (d%19) = false) :
    ∃ x : ℕ, p < 5*x ∧ 5*x ≤ 3*p ∧ ∃ a b : ℕ, a ∣ x ∧ b ∣ x ∧
      ((5*x-p) ∣ a+b ∨ (5*x-p) ∣ a+p*b) := by
  obtain ⟨e,rfl⟩ := hdiv
  have hmod : (d : ZMod 19)*(e : ZMod 19) = (p : ZMod 19) := by
    have hz := congrArg (fun z : ℕ => (z : ZMod 19)) heq
    push_cast at hz
    have h19 : (19 : ZMod 19)=0 := by decide
    have h20 : (20 : ZMod 19)=1 := by decide
    simpa only [h19,h20,add_zero,one_mul] using hz.symm
  have hp' : (p : ZMod 19).val ∈ ([1,2,7,8,10,11,12] : List ℕ) := by
    simpa only [ZMod.val_natCast] using hp
  have hex' : possible (p : ZMod 19).val (d : ZMod 19).val = false := by
    simpa only [ZMod.val_natCast] using hex
  obtain ⟨i,j,hij⟩ := checked_rows _ _ _ hmod hp' hex'
  have hoff : 5*(4*(d*e))-p=19 := by omega
  refine ⟨4*(d*e),by omega,by omega,entry d e i,entry d e j,entry_dvd d e i,entry_dvd d e j,?_⟩
  rw [hoff]
  rcases hij with h | h
  · left
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    simpa only [Nat.cast_add,cast_entry] using h
  · right
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    simpa only [Nat.cast_add,Nat.cast_mul,cast_entry] using h

end Sierpinski.OffsetNineteen
