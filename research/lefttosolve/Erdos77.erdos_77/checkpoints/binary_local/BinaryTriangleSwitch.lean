prelude
import BinaryAntipodal

namespace Erdos77Antipodal

open Erdos77Binary

/-- Simultaneously reversing sheets preserves every pair color. -/
private theorem cancel_switch (p q t : Bool) :
    ((p ^^ t) ^^ (q ^^ t)) = (p ^^ q) := by
  cases p <;> cases q <;> cases t <;> rfl

private theorem anchor_pair (c p : Bool) : ((false ^^ (c ^^ p)) ^^ p) = c := by
  cases c <;> cases p <;> rfl

private theorem two_other (c p q : Bool) : ((c ^^ p) ^^ (c ^^ q)) = (p ^^ q) := by
  cases c <;> cases p <;> cases q <;> rfl

/-- The three sheet choices each occur twice in the parity of the three edge colors. -/
private theorem triangle_cycle (r s t p q z : Bool) :
    ((((r ^^ s) ^^ p) ^^ ((r ^^ t) ^^ q)) ^^ ((s ^^ t) ^^ z)) = ((p ^^ q) ^^ z) := by
  cases r <;> cases s <;> cases t <;> cases p <;> cases q <;> cases z <;> rfl

/-- Once relative sheets have been chosen, a common flip makes them miss the deleted vertex. -/
theorem choose_surviving_sheets {I : Type} (n : Nat) (x : I → Cube n)
    (inj : ∀ {i j}, x i=x j → i=j) (d : I → Bool) :
    ∃ e : I → Bool, (∀ i, (e i,x i) ≠ origin (n+1)) ∧
      ∀ i j, shade n (e i,x i) (e j,x j) = shade n (d i,x i) (d j,x j) := by
  by_cases h : ∃ i, x i=origin n
  · obtain ⟨z,hz⟩ := h
    let e (i : I) := d i ^^ !(d z)
    refine ⟨e,?_,?_⟩
    · intro i eq
      have xi : x i=origin n := congrArg Prod.snd eq
      have iz := inj (xi.trans hz.symm)
      subst i
      have first : e z=false := congrArg Prod.fst eq
      change (d z ^^ !(d z))=false at first
      cases hd : d z <;> simp [hd] at first
    · intro i j
      exact congrArg (fun t => t ^^ dot n (x i) (x j)) (cancel_switch (d i) (d j) (!(d z)))
  · refine ⟨d,?_,fun _ _ => rfl⟩
    intro i eq
    exact h ⟨i,congrArg Prod.snd eq⟩

/-- An injectively indexed family of tails lifts to a monochromatic clique in the punctured graph
if and only if all its triangles based at one chosen anchor have the prescribed dot-product parity. -/
theorem lift_clique_iff_triangle_parity {I : Type} [DecidableEq I] (n : Nat) (a : I)
    (x : I → Cube n) (inj : ∀ {i j}, x i=x j → i=j) (c : Bool) :
    (∃ d : I → Bool, (∀ i, (d i,x i) ≠ origin (n+1)) ∧
      ∀ i j, i≠j → Edge n c (d i,x i) (d j,x j)) ↔
    ∀ i j, i≠a → j≠a → i≠j →
      ((dot n (x a) (x i) ^^ dot n (x a) (x j)) ^^ dot n (x i) (x j))=c := by
  constructor
  · rintro ⟨d,_,edges⟩ i j hi hj hij
    have one := (edges a i (Ne.symm hi)).2.2.2
    have two := (edges a j (Ne.symm hj)).2.2.2
    have three := (edges i j hij).2.2.2
    unfold shade at one two three
    have eq := triangle_cycle (d a) (d i) (d j) (dot n (x a) (x i)) (dot n (x a) (x j)) (dot n (x i) (x j))
    rw [one,two,three] at eq
    cases c <;> exact eq.symm
  · intro tri
    let d (i : I) := if i=a then false else c ^^ dot n (x a) (x i)
    have atAnchor {j : I} (hj : j≠a) : shade n (d a,x a) (d j,x j)=c := by
      simp only [shade,d,if_pos rfl,if_neg hj]
      exact anchor_pair c _
    have pair {i j : I} (hij : i≠j) : shade n (d i,x i) (d j,x j)=c := by
      by_cases hi : i=a
      · subst i
        exact atAnchor (Ne.symm hij)
      by_cases hj : j=a
      · subst j
        exact (shade_comm n (d i,x i) (d a,x a)).trans (atAnchor hi)
      simp only [shade,d,if_neg hi,if_neg hj,two_other]
      exact tri i j hi hj hij
    obtain ⟨e,surv,same⟩ := choose_surviving_sheets n x inj d
    refine ⟨e,surv,?_⟩
    intro i j hij
    exact ⟨surv i,surv j,fun eq => hij (inj (congrArg Prod.snd eq)),(same i j).trans (pair hij)⟩

end Erdos77Antipodal

#print axioms Erdos77Antipodal.choose_surviving_sheets
#print axioms Erdos77Antipodal.lift_clique_iff_triangle_parity
