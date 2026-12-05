import FleetHelpers.IncompleteEquality
import FleetHelpers.SixMatchingTransport
import Mathlib.Data.Fintype.EquivFin

namespace FleetHelpers.SixMatchingWeights

open Finset FleetHelpers.IncompletePattern FleetHelpers.IncompleteAveraging

variable {I : Type*} [Fintype I] [DecidableEq I]

omit [Fintype I] in
private theorem hole_binary (p : I → I → I → Bool) (i j : I) :
    hole p i j=0 ∨ hole p i j=1 := by
  by_cases eq : i=j
  · simp [hole,eq]
  · cases q : !(p i i j || p j j i) <;> simp [hole,eq,bit,q]

omit [Fintype I] in
private theorem hole_symm (p : I → I → I → Bool) (i j : I) :
    hole p i j=hole p j i := by
  by_cases eq : i=j
  · subst j
    rfl
  · simp [hole,eq,Ne.symm eq,Bool.or_comm]

/-- A uniformly weighted vertex of missing mass one sixth at weights one
sixth has exactly one omitted double-pattern partner. -/
theorem unique_partner (p : I → I → I → Bool) (x : I → ℝ) (uniform : ∀ i,x i=1/6)
    (i : I) (row : missing p x i=1/6) : ∃! j : I,hole p i j=1 := by
  classical
  let C := univ.filter fun j => hole p i j=1
  have point (j : I) : x j*(hole p i j : ℝ) = if hole p i j=1 then 1/6 else 0 := by
    rcases hole_binary p i j with h | h <;> simp [h,uniform]
  have number : missing p x i = (C.card:ℝ)*(1/6) := by
    calc
      _ = ∑ j : I,if hole p i j=1 then (1/6:ℝ) else 0 := sum_congr rfl fun j _ => point j
      _ = ∑ _j ∈ C,(1/6:ℝ) := by simp only [C,sum_filter]
      _ = _ := by simp [nsmul_eq_mul]
  have oneReal : (C.card:ℝ)=1 := by linarith only [number,row]
  have one : C.card=1 := by exact_mod_cast oneReal
  obtain ⟨j,single⟩ := card_eq_one.mp one
  have mem (k : I) : hole p i k=1 ↔ k=j := by
    calc
      _ ↔ k∈C := by simp [C]
      _ ↔ _ := by simp [single]
  exact ⟨j,(mem j).2 rfl,fun k hk => (mem k).1 hk⟩

theorem numbering (p : I → I → I → Bool) (x : I → ℝ)
    (card : Fintype.card I=6) (uniform : ∀ i,x i=1/6) (rows : ∀ i,missing p x i=1/6) :
    ∃ e : I ≃ Fin 6,∀ i j : I,hole p i j=1 ↔ i≠j ∧ (e i).val/2=(e j).val/2 := by
  classical
  have unique (i : I) := unique_partner p x uniform i (rows i)
  let g (i : I) : I := Classical.choose (unique i)
  have yes (i : I) : hole p i (g i)=1 := (Classical.choose_spec (unique i)).1
  have iff (i j : I) : g i=j ↔ hole p i j=1 :=
    ⟨fun e => e ▸ yes i,fun h => ((Classical.choose_spec (unique i)).2 j h).symm⟩
  have invol (i : I) : g (g i)=i := (iff (g i) i).2 ((hole_symm p (g i) i).trans (yes i))
  have fixed (i : I) : g i≠i := by
    intro eq
    have impossible := (iff i i).1 eq
    simp [hole] at impossible
  let e : I ≃ Fin 6 := Fintype.equivFinOfCardEq card
  let f (i : Fin 6) := e (g (e.symm i))
  have fv : SixMatchingLabels.valid f := by
    intro i
    constructor
    · intro hi
      exact fixed (e.symm i) (by simpa [f] using congrArg e.symm hi)
    · simp [f,invol]
  obtain ⟨w,inj,onto,paired⟩ := SixMatchingLabels.exists_alignment f fv
  let perm : Fin 6 ≃ Fin 6 := Equiv.ofBijective (SixColorMasks.relabel w) ⟨inj,onto⟩
  refine ⟨e.trans perm,fun i j => ?_⟩
  rw [← iff]
  have pp := paired (e i) (e j)
  change g i=j ↔ i≠j ∧ (SixColorMasks.relabel w (e i)).val/2=(SixColorMasks.relabel w (e j)).val/2
  simpa only [f,Equiv.symm_apply_apply,ne_eq,Equiv.apply_eq_iff_eq] using pp

/-- Obtain a matching-respecting numbering from the actual score equality. -/
theorem actual (p : I → I → I → Bool) (h : FourFree p)
    (s12 : ∀ i j k,p i j k=p j i k) (s23 : ∀ i j k,p i j k=p i k j)
    (x : I → ℝ) (pos : ∀ i,0<x i) (mass : ∑ i,x i=1)
    (small : ∀ i,x i<1/3) (cover : ∀ i,x i+3*missing p x i≤2/3)
    (attains : score p x=5/9) :
    ∃ e : I ≃ Fin 6,∀ i j : I,hole p i j=1 ↔ i≠j ∧ (e i).val/2=(e j).val/2 := by
  obtain ⟨n,u,rows⟩ := IncompleteEquality.actual h s12 s23 x pos mass small cover attains
  exact numbering p x n u (fun i => (rows i).2)

#print axioms actual
end FleetHelpers.SixMatchingWeights
