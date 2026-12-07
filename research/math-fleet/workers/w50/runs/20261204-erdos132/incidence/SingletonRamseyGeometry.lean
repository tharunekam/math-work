import RamseySeven
import SingletonDiamond

namespace Erdos132.RamseySeven

theorem below_iff (i j : Nat) : below i j=true ↔ i<j := by
  induction i generalizing j with
  | zero => cases j <;> simp [below]
  | succ i ih =>
    cases j with
    | zero => simp [below]
    | succ j => simpa only [below,Nat.succ_lt_succ_iff] using ih j

/-- A symmetric marked relation on seven sites with no four-cycle has
three distinct labelled sites joined exclusively by unmarked edges. -/
theorem frozen_triangle (edge : Nat → Nat → Prop)
    (flip : ∀ i j, edge i j → edge j i)
    (noCycle : ∀ i j k l : Nat, i<7 → j<7 → k<7 → l<7 → i≠j → k≠l →
      edge i k → edge i l → edge j k → edge j l → False) :
    ∃ a b c : Nat, a<b ∧ b<c ∧ c<7 ∧ ¬edge a b ∧ ¬edge a c ∧ ¬edge b c := by
  classical
  let g := fun i j => decide (edge i j)
  have on {i j : Nat} (h : g i j=true) : edge i j := of_decide_eq_true h
  have off {i j : Nat} (h : g i j=false) : ¬edge i j := of_decide_eq_false h
  cases frozen_or_diamond g with
  | frozen a b c ab bc size e0 e1 e2 =>
    exact ⟨a,b,c,(below_iff _ _).mp ab,(below_iff _ _).mp bc,(below_iff _ _).mp size,
      off e0,off e1,off e2⟩
  | diamond0 a b c d ab bc cd size eac ead ebc ebd ecd =>
    have hab := (below_iff _ _).mp ab
    have hbc := (below_iff _ _).mp bc
    have hcd := (below_iff _ _).mp cd
    have hd := (below_iff _ _).mp size
    exact False.elim (noCycle a b c d (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (on eac) (on ead) (on ebc) (on ebd))
  | diamond1 a b c d ab bc cd size eab ead ebc ebd ecd =>
    have hab := (below_iff _ _).mp ab
    have hbc := (below_iff _ _).mp bc
    have hcd := (below_iff _ _).mp cd
    have hd := (below_iff _ _).mp size
    exact False.elim (noCycle a c b d (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (on eab) (on ead) (flip _ _ (on ebc)) (on ecd))
  | diamond2 a b c d ab bc cd size eab eac ebc ebd ecd =>
    have hab := (below_iff _ _).mp ab
    have hbc := (below_iff _ _).mp bc
    have hcd := (below_iff _ _).mp cd
    have hd := (below_iff _ _).mp size
    exact False.elim (noCycle a d b c (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (on eab) (on eac) (flip _ _ (on ebd)) (flip _ _ (on ecd)))
  | diamond3 a b c d ab bc cd size eab eac ead ebd ecd =>
    have hab := (below_iff _ _).mp ab
    have hbc := (below_iff _ _).mp bc
    have hcd := (below_iff _ _).mp cd
    have hd := (below_iff _ _).mp size
    exact False.elim (noCycle a d b c (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (on eab) (on eac) (flip _ _ (on ebd)) (flip _ _ (on ecd)))
  | diamond4 a b c d ab bc cd size eab eac ead ebc ecd =>
    have hab := (below_iff _ _).mp ab
    have hbc := (below_iff _ _).mp bc
    have hcd := (below_iff _ _).mp cd
    have hd := (below_iff _ _).mp size
    exact False.elim (noCycle a c b d (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (on eab) (on ead) (flip _ _ (on ebc)) (on ecd))
  | diamond5 a b c d ab bc cd size eab eac ead ebc ebd =>
    have hab := (below_iff _ _).mp ab
    have hbc := (below_iff _ _).mp bc
    have hcd := (below_iff _ _).mp cd
    have hd := (below_iff _ _).mp size
    exact False.elim (noCycle a b c d (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (on eac) (on ead) (on ebc) (on ebd))

open Erdos132.CircleCubes (XY dSq)

/-- A seven-site planar set always contains a triangle whose three squared
lengths belong to F if exactly one squared length can lie outside F. -/
theorem field_frozen_triangle (F : Subfield ℝ) (p : Fin 7 → XY) (inj : Function.Injective p)
    {d : ℝ} (foreign : d∉F)
    (palette : ∀ i j, dSq (p i) (p j)=d ∨ dSq (p i) (p j)∈F) :
    ∃ i j k : Fin 7, i≠j ∧ i≠k ∧ j≠k ∧
      dSq (p i) (p j)∈F ∧ dSq (p i) (p k)∈F ∧ dSq (p j) (p k)∈F := by
  classical
  let idx := fun n : Nat => if h : n<7 then (⟨n,h⟩ : Fin 7) else 0
  let edge := fun i j : Nat => dSq (p (idx i)) (p (idx j))=d
  have distinct {i j : Nat} (hi : i<7) (hj : j<7) (ne : i≠j) : idx i≠idx j := by
    intro eq
    apply ne
    simpa only [idx,dif_pos hi,dif_pos hj] using (congrArg Fin.val eq)
  have swap (i j : Nat) (h : edge i j) : edge j i := by
    change dSq (p (idx j)) (p (idx i))=d
    calc
      _ = dSq (p (idx i)) (p (idx j)) := by unfold dSq; ring
      _ = d := h
  obtain ⟨a,b,c,ab,bc,cn,nab,nac,nbc⟩ := frozen_triangle edge swap (by
    intro i j k l hi hj hk hl ij kl ik il jk jl
    exact CircleCubes.no_field_four_cycle F (inj.ne (distinct hi hj ij)) (inj.ne (distinct hk hl kl))
      foreign (palette _ _) (palette _ _) ik il jk jl)
  have an : a<7 := by omega
  have bn : b<7 := by omega
  exact ⟨idx a,idx b,idx c,distinct an bn (by omega),distinct an cn (by omega),
    distinct bn cn (by omega),(palette _ _).resolve_left nab,(palette _ _).resolve_left nac,
    (palette _ _).resolve_left nbc⟩

end Erdos132.RamseySeven

#print axioms Erdos132.RamseySeven.frozen_triangle
#print axioms Erdos132.RamseySeven.field_frozen_triangle
