module
prelude
public import RationalPowerOrder

@[expose] public section
namespace Erdos41.MarkedSignedRepresentations
open RationalPowerOrder

private theorem short (P : Nat → Prop) (h : BH 3 P) (a : Nat) (pa : P a) (l r : List Nat)
    (pl : ∀ z∈l,P z) (pr : ∀ z∈r,P z) (len : l.length≤3) (bal : l.length=r.length)
    (eqn : l.sum=r.sum) : l.Perm r := by
  let fill:=List.replicate (3-l.length) a
  have ok (t : Nat) (ht : t∈fill) : P t := (List.eq_of_mem_replicate ht) ▸ pa
  apply (List.perm_append_left_iff fill).mp
  apply h
  · intro z hz; exact (List.mem_append.mp hz).elim (ok z) (pl z)
  · intro z hz; exact (List.mem_append.mp hz).elim (ok z) (pr z)
  · simp [fill]; omega
  · simp [fill]; omega
  · simp [eqn]

private theorem shared (P : Nat → Prop) (h : BH 3 P) (l r : List Nat) (a : Nat)
    (pl : ∀ z∈l,P z) (pr : ∀ z∈r,P z) (len : l.length≤4) (bal : l.length=r.length)
    (left : a∈l) (right : a∈r) (eqn : l.sum=r.sum) : l.Perm r := by
  have x:=List.perm_cons_erase left
  have y:=List.perm_cons_erase right
  have lx:=x.length_eq
  have ly:=y.length_eq
  have sx:=x.sum_nat
  have sy:=y.sum_nat
  simp only [List.length_cons] at lx ly
  simp only [List.sum_cons] at sx sy
  have reduced:=short P h a (pl a left) (l.erase a) (r.erase a)
    (fun z hz => pl z (List.mem_of_mem_erase hz)) (fun z hz => pr z (List.mem_of_mem_erase hz))
    (by omega) (by omega) (by omega)
  exact x.trans ((reduced.cons a).trans y.symm)

private theorem unmix (x y u v : List Nat) (dx : ∀ z∈x,z∉y) (du : ∀ z∈u,z∉v)
    (mix : (x++v).Perm (u++y)) : x.Perm u ∧ y.Perm v := by
  have each (z : Nat) : x.count z=u.count z ∧ y.count z=v.count z := by
    have all:=List.perm_iff_count.mp mix z
    simp only [List.count_append] at all
    have first : x.count z=0 ∨ y.count z=0 := by
      by_cases yes : z∈x
      · exact Or.inr (List.count_eq_zero.mpr (dx z yes))
      · exact Or.inl (List.count_eq_zero.mpr yes)
    have second : u.count z=0 ∨ v.count z=0 := by
      by_cases yes : z∈u
      · exact Or.inr (List.count_eq_zero.mpr (du z yes))
      · exact Or.inl (List.count_eq_zero.mpr yes)
    omega
  exact ⟨List.perm_iff_count.mpr (fun z => (each z).1),List.perm_iff_count.mpr (fun z => (each z).2)⟩

/-- In all fixed-arity disjoint signed records with at most four terms
and fixed total value, one common marked vertex on the same sign fixes
the entire record, including repeated terms. -/
theorem unique (P : Nat → Prop) (h : BH 3 P) (x y u v : List Nat)
    (px : ∀ z∈x,P z) (py : ∀ z∈y,P z) (pu : ∀ z∈u,P z) (pv : ∀ z∈v,P z)
    (dx : ∀ z∈x,z∉y) (du : ∀ z∈u,z∉v) (lx : x.length=u.length) (ly : y.length=v.length)
    (arity : x.length+y.length≤4) (eqn : x.sum+v.sum=u.sum+y.sum) (a : Nat)
    (mark : (a∈x ∧ a∈u) ∨ (a∈y ∧ a∈v)) : x.Perm u ∧ y.Perm v := by
  have left (z : Nat) (hz : z∈x++v) : P z := (List.mem_append.mp hz).elim (px z) (pv z)
  have right (z : Nat) (hz : z∈u++y) : P z := (List.mem_append.mp hz).elim (pu z) (py z)
  have present : a∈x++v ∧ a∈u++y := by rcases mark with ⟨a₁,a₂⟩|⟨a₁,a₂⟩ <;> simp [a₁,a₂]
  apply unmix x y u v dx du
  exact shared P h _ _ a left right (by simpa [←ly] using arity) (by simp [lx,ly])
    present.1 present.2 (by simpa using eqn)

end Erdos41.MarkedSignedRepresentations
#print axioms Erdos41.MarkedSignedRepresentations.unique
