import PackedNum
import RowCheck
import Mathlib.Tactic.Ring

namespace MO121687.FiniteGrid.Packed
open Finset
open MO121687.TopBox (cachedGap)

private def term (a e d : ℕ) := e.choose d * a^d

def atomPos (r : Record) (i j d : ℕ) : ℕ :=
  let g := r.g
  let L := 2*(r.a+i)+(r.c+j)
  wt r i j*g^2*term (g-1) L d

def atomNeg (r : Record) (i j d : ℕ) : ℕ :=
  let g := r.g
  let u := r.a+i
  let v := r.c+j
  let L := 2*u+v
  wt r i j*((g-u)*(g-v)*term g L d+u*(g-v)*term g (L-2) d+
    (g-u)*v*term g (L-1) d+u*v*term g (L-3) d)

private theorem pow_pack (a B e D : ℕ) (he : e≤D) :
    (1+a*B)^e = ∑ d ∈ range (D+1), term a e d*B^d := by
  calc
    _ = ∑ d ∈ range (e+1), term a e d*B^d := by
      rw [add_comm 1,add_pow]
      apply sum_congr rfl
      intro d _
      simp [term,mul_pow,mul_assoc,mul_left_comm,mul_comm]
    _ = _ := by
      apply sum_subset (range_mono (by omega))
      intro d _ hd
      rw [mem_range] at hd
      simp [term,Nat.choose_eq_zero_of_lt (by omega : e<d)]

theorem atom_fst_eq_sum (p : Param) (r : Record) (i j : ℕ)
    (hu : r.a+i≤r.g) (hv : r.c+j≤r.g) :
    (atom p r i j).1 = ∑ d ∈ range (3*r.g+1), atomPos r i j d*p.base^d := by
  dsimp only [atom,atomPos]
  rw [pow_pack _ _ _ (3*r.g) (by omega),mul_sum]
  apply sum_congr rfl
  intro d _
  ac_rfl

theorem atom_snd_eq_sum (p : Param) (r : Record) (i j : ℕ)
    (hu : r.a+i≤r.g) (hv : r.c+j≤r.g) :
    (atom p r i j).2 = ∑ d ∈ range (3*r.g+1), atomNeg r i j d*p.base^d := by
  dsimp only [atom,atomNeg]
  rw [pow_pack _ _ _ (3*r.g) (by omega),pow_pack _ _ _ (3*r.g) (by omega),
    pow_pack _ _ _ (3*r.g) (by omega),pow_pack _ _ _ (3*r.g) (by omega)]
  simp only [mul_sum,←sum_add_distrib]
  apply sum_congr rfl
  intro d _
  ring

theorem atom_signed (r : Record) (i j d : ℕ) :
    (atomPos r i j d:ℤ) - atomNeg r i j d =
      (wt r i j:ℤ)*cachedGap r.g d (r.a+i) (r.c+j) := by
  simp only [atomPos,atomNeg,term,cachedGap,MO121687.CertifiedChoose.choose_eq,
    Nat.cast_mul,Nat.cast_pow,Nat.cast_add]
  ring

theorem atom_signed_recordGrid (r : Record) (i j d : ℕ) (hp : r.pointwise=false) :
    (atomPos r i j d:ℤ) - atomNeg r i j d = recordGrid r d i j := by
  rw [atom_signed]
  simp [recordGrid,wt,MO121687.TopBox.weight,hp,mul_assoc]

/-- The sum of all positive-side radix coefficients is bounded by its value at one. -/
theorem atomPos_sum_le (r : Record) (i j : ℕ) (hu : r.a+i≤r.g) (hv : r.c+j≤r.g) :
    (∑ d ∈ range (3*r.g+1), atomPos r i j d) ≤ wt r i j*r.g^2*(r.g+1)^(3*r.g) := by
  let p : Param := { param r.g with base:=1 }
  have hh := atom_fst_eq_sum p r i j hu hv
  simp only [p,atom,mul_one,one_pow] at hh
  rw [← hh]
  apply Nat.mul_le_mul_left
  exact (Nat.pow_le_pow_left (by omega : 1+(r.g-1)≤r.g+1) _).trans
    (Nat.pow_le_pow_right (by omega) (by omega))

/-- The four nonnegative flags sum to g² before their powers are inserted. -/
theorem atomNeg_sum_le (r : Record) (i j : ℕ) (hu : r.a+i≤r.g) (hv : r.c+j≤r.g) :
    (∑ d ∈ range (3*r.g+1), atomNeg r i j d) ≤ wt r i j*r.g^2*(r.g+1)^(3*r.g) := by
  let p : Param := { param r.g with base:=1 }
  have hh := atom_snd_eq_sum p r i j hu hv
  simp only [p,atom,mul_one,one_pow] at hh
  rw [← hh]
  let g := r.g
  let u := r.a+i
  let v := r.c+j
  let L := 2*u+v
  let M := (g+1)^(3*g)
  have hL : L≤3*g := by dsimp [L,u,v,g]; omega
  have hP (e : ℕ) (he : e≤3*g) : (1+g)^e≤M := by
    dsimp [M]
    rw [add_comm 1]
    exact Nat.pow_le_pow_right (by omega) he
  have hflag : (g-u)*(g-v)+u*(g-v)+(g-u)*v+u*v = g^2 := by
    calc
      _ = ((g-u)+u)*((g-v)+v) := by ring
      _ = _ := by rw [Nat.sub_add_cancel hu,Nat.sub_add_cancel hv]; ring
  change wt r i j*((g-u)*(g-v)*(1+g)^L+u*(g-v)*(1+g)^(L-2)+
    (g-u)*v*(1+g)^(L-1)+u*v*(1+g)^(L-3))≤wt r i j*g^2*M
  calc
    _ ≤ wt r i j*((g-u)*(g-v)*M+u*(g-v)*M+(g-u)*v*M+u*v*M) := by
      apply Nat.mul_le_mul_left
      exact add_le_add (add_le_add (add_le_add (Nat.mul_le_mul_left _ (hP _ hL))
        (Nat.mul_le_mul_left _ (hP _ (by omega)))) (Nat.mul_le_mul_left _ (hP _ (by omega))))
        (Nat.mul_le_mul_left _ (hP _ (by omega)))
    _ = wt r i j*((g-u)*(g-v)+u*(g-v)+(g-u)*v+u*v)*M := by ring
    _ = _ := by rw [hflag]

end MO121687.FiniteGrid.Packed

#print axioms MO121687.FiniteGrid.Packed.atom_signed_recordGrid
#print axioms MO121687.FiniteGrid.Packed.atom_fst_eq_sum
#print axioms MO121687.FiniteGrid.Packed.atom_snd_eq_sum
#print axioms MO121687.FiniteGrid.Packed.atomPos_sum_le
#print axioms MO121687.FiniteGrid.Packed.atomNeg_sum_le
