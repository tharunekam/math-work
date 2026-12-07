import RamseyProductSplit
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Order.Lattice.Nat

namespace Erdos77PascalModel

/-- Avoider masses obtainable by the three elementary graph operations
and enlarging either permitted clique size. -/
inductive Expr (h : ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ → Prop where
  | atom (a b : ℕ) : Expr h a b (h a b)
  | empty (a b : ℕ) : Expr h a b 0
  | widen {a b c d m} : Expr h a b m → a≤c → b≤d → Expr h c d m
  | red {a b c d m n} : Expr h a b m → Expr h c d n → Expr h (a+c) (max b d) (m+n)
  | blue {a b c d m n} : Expr h a b m → Expr h c d n → Expr h (max a c) (b+d) (m+n)
  | product {a b c d m n} : Expr h a b m → Expr h c d n → Expr h (a*c) (b*d) (m*n)

structure BaseAxioms (h : ℕ → ℕ → ℕ) : Prop where
  zero_row (b : ℕ) : h 0 b=0
  zero_col (a : ℕ) : h a 0=0
  step (a b : ℕ) : h (a+1) (b+1)≤h a (b+1)+h (a+1) b+1

private theorem atom_positive {h : ℕ → ℕ → ℕ} (B : BaseAxioms h)
    {a b : ℕ} (pos : 0<h a b) : 0<a ∧ 0<b := by
  constructor
  · by_contra! ha
    have az : a=0 := by omega
    rw [az,B.zero_row] at pos
    omega
  · by_contra! hb
    have bz : b=0 := by omega
    rw [bz,B.zero_col] at pos
    omega

theorem Expr.positive_caps {h : ℕ → ℕ → ℕ} (B : BaseAxioms h)
    {a b m : ℕ} (e : Expr h a b m) : 0<m → 0<a ∧ 0<b := by
  induction e with
  | atom a b => exact atom_positive B
  | empty a b => omega
  | widen e ha hb ih =>
    intro pos
    have sides := ih pos
    omega
  | @red a b c d m n l r il ir =>
    intro pos
    by_cases mp : 0<m
    · obtain ⟨ap,bp⟩ := il mp
      exact ⟨by omega,bp.trans_le (le_max_left _ _)⟩
    · obtain ⟨cp,dp⟩ := ir (by omega)
      exact ⟨by omega,dp.trans_le (le_max_right _ _)⟩
  | @blue a b c d m n l r il ir =>
    intro pos
    by_cases mp : 0<m
    · obtain ⟨ap,bp⟩ := il mp
      exact ⟨ap.trans_le (le_max_left _ _),by omega⟩
    · obtain ⟨cp,dp⟩ := ir (by omega)
      exact ⟨cp.trans_le (le_max_right _ _),by omega⟩
  | @product a b c d m n l r il ir =>
    intro pos
    have mp : 0<m := Nat.pos_of_mul_pos_right pos
    have np : 0<n := Nat.pos_of_mul_pos_left pos
    obtain ⟨ap,bp⟩ := il mp
    obtain ⟨cp,dp⟩ := ir np
    exact ⟨Nat.mul_pos ap cp,Nat.mul_pos bp dp⟩

def Splits (h : ℕ → ℕ → ℕ) (a b m : ℕ) : Prop :=
  ∃ u v, Expr h (a-1) b u ∧ Expr h a (b-1) v ∧ m≤u+v+1

private theorem Splits.widen {h : ℕ → ℕ → ℕ} {a b c d m : ℕ}
    (sp : Splits h a b m) (ha : a≤c) (hb : b≤d) : Splits h c d m := by
  obtain ⟨u,v,r,s,bound⟩ := sp
  exact ⟨u,v,r.widen (Nat.sub_le_sub_right ha 1) hb,s.widen ha (Nat.sub_le_sub_right hb 1),bound⟩

/-- Every positive formal construction splits at a vertex of the expression
into two one-smaller capacity witnesses, including products of arbitrary depth. -/
theorem Expr.split {h : ℕ → ℕ → ℕ} (B : BaseAxioms h) {a b m : ℕ}
    (e : Expr h a b m) : 0<m → Splits h a b m := by
  induction e with
  | atom a b =>
    intro pos
    obtain ⟨ap,bp⟩ := atom_positive B pos
    have step := B.step (a-1) (b-1)
    rw [show a-1+1=a by omega,show b-1+1=b by omega] at step
    exact ⟨_,_,Expr.atom _ _,Expr.atom _ _,step⟩
  | empty a b => omega
  | widen e ha hb ih => exact fun p => (ih p).widen ha hb
  | @red a b c d m n l r il ir =>
    intro pos
    by_cases mp : 0<m
    · obtain ⟨u,v,left,blue,old⟩ := il mp
      have ap := (l.positive_caps B mp).1
      have red := Expr.red left r
      rw [show a-1+c=a+c-1 by omega] at red
      exact ⟨u+n,v,red,blue.widen (by omega)
        (Nat.sub_le_sub_right (le_max_left b d) 1),by omega⟩
    · have mz : m=0 := by omega
      rw [mz,Nat.zero_add] at pos ⊢
      exact (ir pos).widen (by omega) (le_max_right _ _)
  | @blue a b c d m n l r il ir =>
    intro pos
    by_cases mp : 0<m
    · obtain ⟨u,v,red,right,old⟩ := il mp
      have bp := (l.positive_caps B mp).2
      have blue := Expr.blue right r
      rw [show b-1+d=b+d-1 by omega] at blue
      exact ⟨u,v+n,red.widen (Nat.sub_le_sub_right (le_max_left a c) 1) (by omega),
        blue,by omega⟩
    · have mz : m=0 := by omega
      rw [mz,Nat.zero_add] at pos ⊢
      exact (ir pos).widen (le_max_right _ _) (by omega)
  | @product a b c d m n l r il ir =>
    intro pos
    have mp : 0<m := Nat.pos_of_mul_pos_right pos
    have np : 0<n := Nat.pos_of_mul_pos_left pos
    obtain ⟨ap,bp⟩ := l.positive_caps B mp
    obtain ⟨cp,dp⟩ := r.positive_caps B np
    obtain ⟨u,v,gR,gB,hm⟩ := il mp
    obtain ⟨x,y,jR,jB,hn⟩ := ir np
    exact product_split_witness (F:=Expr h) ⟨Expr.red,Expr.blue,Expr.product⟩
      ap bp cp dp r gR gB jR jB hm hn

/-- The full operation closure is finite with the classical binomial ceiling. -/
theorem expression_mass_lt_choose {h : ℕ → ℕ → ℕ} (B : BaseAxioms h) (a b : ℕ) :
    ∀ m, Expr h a b m → m<(a+b).choose a := by
  induction a generalizing b with
  | zero =>
    intro m e
    have mp : m=0 := by
      by_contra! nz
      have bad := (e.positive_caps B (by omega)).1
      omega
    simp [mp]
  | succ a ia =>
    induction b with
    | zero =>
      intro m e
      have mp : m=0 := by
        by_contra! nz
        have bad := (e.positive_caps B (by omega)).2
        omega
      simp [mp]
    | succ b ib =>
      intro m e
      by_cases mp : 0<m
      · obtain ⟨u,v,red,blue,mass⟩ := e.split B mp
        have left := ia (b+1) u red
        have right := ib v blue
        rw [show a+1+(b+1)=(a+b+1)+1 by omega,Nat.choose_succ_succ]
        rw [show a+(b+1)=a+b+1 by omega] at left
        rw [show a+1+b=a+b+1 by omega] at right
        change m < (a+b+1).choose a + (a+b+1).choose (a+1)
        omega
      · have mz : m=0 := by omega
        rw [mz]
        exact Nat.choose_pos (by omega)

end Erdos77PascalModel

#print axioms Erdos77PascalModel.Expr.positive_caps
#print axioms Erdos77PascalModel.Expr.split
#print axioms Erdos77PascalModel.expression_mass_lt_choose
