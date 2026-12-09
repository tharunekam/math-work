import EightPhysicalColor
import E19PairBudget
import SevenFinGeometry

namespace Erdos19.EightSearch
open E19Certificate E19Seven

private def ix (n : Nat) : Fin 8 := ⟨n%8,Nat.mod_lt _ (by decide)⟩

private theorem ix_of_val (i : Fin 8) : ix i.val=i := Fin.ext (Nat.mod_eq_of_lt i.isLt)

private theorem sum_eight (f : Fin 8 → Nat) :
    ((List.range 6).map (fun i => f (ix i))).sum+f 6+f 7=∑ i : Fin 8,f i := by
  change (f 0+(f 1+(f 2+(f 3+(f 4+(f 5+0))))))+f 6+f 7=_
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,Fin.succ_zero_eq_one]
  omega

/-- Eight large lines with a specified six-clique satisfy the registered
coloring conclusion using only the original finite-linear-space hypotheses. -/
theorem color_eight_with_six_clique (L : Family) (label : Fin 8 ≃ ↥(large L))
    (clique : ∀ i j : Fin 8,i.val<6 → j.val<6 → i≠j →
      ((label i).val∩(label j).val).Nonempty)
    (minimum : ∀ a∈L,2≤a.card)
    (linear : ∀ a∈L,∀ b∈L,a≠b → (a∩b).card≤1)
    (cover : ∀ i j : Point,i≠j → ∃ a∈L,i∈a ∧ j∈a)
    (many : 55≤L.card) (cap : ∀ a∈L,a.card≤5)
    (support : ((large L).biUnion id).card=13) :
    ∃ c : L → Fin 13, ∀ A B : L,A≠B → (A.val∩B.val).Nonempty → c A≠c B := by
  classical
  let rows:=fun i : Fin 8 => (label i).val
  let inc:=fun i p : Nat => decide (E19Seven.FinGeometry.pt p∈rows (ix i))
  have read (i : Fin 8) (p : Point) : inc i.val p.val=true ↔ p∈(label i).val := by
    simp [inc,rows,ix_of_val]
  have range (i : Fin 8) := Finset.mem_filter.mp (label i).property
  have count (i : Nat) : (List.range 13).countP (inc i)=(rows (ix i)).card :=
    E19Seven.FinGeometry.count_line _
  have sizes (i : Fin 8) : 3≤(rows i).card ∧ (rows i).card≤5 :=
    ⟨(range i).2,cap _ (range i).1⟩
  have ix_val {i : Nat} (h : i<8) : (ix i).val=i := Nat.mod_eq_of_lt h
  have diff {i j : Nat} (lt : i<j) (hi : j<8) : ix i≠ix j := by
    intro e
    have same:=congrArg Fin.val e
    rw [ix_val (Nat.lt_trans lt hi),ix_val hi] at same
    omega
  have total : (large L).biUnion id=Finset.univ :=
    Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by simpa only [support,Finset.card_univ,Fintype.card_fin])
  have physical := E19PairBudget.budget_23 L minimum linear cover many
  have each (i : Fin 8) : E19Seven.cost (rows i).card=E19PairBudget.cost (rows i) := by
    obtain ⟨lo,hi⟩:=sizes i
    have cases : (rows i).card=3 ∨ (rows i).card=4 ∨ (rows i).card=5 := by omega
    rcases cases with h|h|h <;> simp only [E19PairBudget.cost,h] <;> decide
  have ordered : (∑ i : Fin 8,E19Seven.cost (rows i).card)≤23 := by
    calc
      _ = ∑ i : Fin 8,E19PairBudget.cost (rows i) := Finset.sum_congr rfl (fun i _ => each i)
      _ = ∑ a : ↥(large L),E19PairBudget.cost a.val := Equiv.sum_comp label _
      _ = ∑ b∈large L,E19PairBudget.cost b :=
        (Finset.sum_subtype (large L) (fun _ => Iff.rfl) E19PairBudget.cost).symm
      _ ≤ 23 := physical
  apply color_registered_eight label inc read minimum linear
  · intro i j lt hi
    have hj : j<8 := by omega
    have hi' : i<8 := by omega
    obtain ⟨v,hv⟩:=clique (ix i) (ix j) (by rw [ix_val hi']; omega)
      (by rw [ix_val hj]; exact hi) (diff lt hj)
    obtain ⟨inI,inJ⟩:=Finset.mem_inter.mp hv
    exact ⟨v.val,List.mem_range.mpr v.isLt,by simpa [inc,rows] using inI,
      by simpa [inc,rows] using inJ⟩
  · intro i j lt hi x hx y hy ax bx ay by'
    have d : rows (ix i)≠rows (ix j) :=
      fun h => diff lt hi (label.injective (Subtype.ext h))
    have bound:=linear _ (range (ix i)).1 _ (range (ix j)).1 d
    have equal:=Finset.card_le_one.mp bound _ (Finset.mem_inter.mpr
      ⟨of_decide_eq_true ax,of_decide_eq_true bx⟩) _ (Finset.mem_inter.mpr
      ⟨of_decide_eq_true ay,of_decide_eq_true by'⟩)
    simpa [E19Seven.FinGeometry.pt,Nat.mod_eq_of_lt (List.mem_range.mp hx),
      Nat.mod_eq_of_lt (List.mem_range.mp hy)] using congrArg Fin.val equal
  · intro i
    simpa only [count,ix_of_val] using sizes i
  · intro p _
    have hit : E19Seven.FinGeometry.pt p∈(large L).biUnion id := total ▸ Finset.mem_univ _
    obtain ⟨a,ha,member⟩:=Finset.mem_biUnion.mp hit
    let i:=label.symm ⟨a,ha⟩
    have equal : rows i=a := congrArg Subtype.val (label.apply_symm_apply ⟨a,ha⟩)
    refine ⟨i.val,i.isLt,?_⟩
    simpa [inc,ix_of_val,equal] using member
  · have s:=sum_eight (fun i => E19Seven.cost (rows i).card)
    simpa only [earlierSizes,List.map_map,Function.comp_def,count] using (s.le.trans ordered)

#print axioms color_eight_with_six_clique
end Erdos19.EightSearch
