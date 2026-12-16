import E19CensusBound
import Init.Data.List.Sort.Lemmas

namespace E19CensusOrder
open E19AutomaticExtension E19LayerWitness E19Unordered E19CensusInduction
abbrev card (m : Nat) := (points m).length

/-- Conditions on a family of unordered rows. They make no assumption
about the ordering chosen for the census. -/
structure Geometry (rows : List Nat) : Prop where
  distinct : rows.Nodup
  bounded : ∀ m ∈ rows, m < 2^12
  size : ∀ m ∈ rows, 3 ≤ card m ∧ card m < 6
  linear : ∀ m ∈ rows, ∀ r ∈ rows, m ≠ r → ∀ x y, m.testBit x = true → m.testBit y = true →
    r.testBit x = true → r.testBit y = true → x = y
  budget : loss rows ≤ 23

private theorem perm_iso {xs ys : List Nat} (p : xs.Perm ys) : Equivalent 12 xs ys := by
  refine ⟨id,id,fun _ => rfl,fun _ => rfl,fun _ _ => rfl,?_,?_⟩
  · exact fun m hm => ⟨m,p.mem_iff.mp hm,fun _ => rfl⟩
  · exact fun m hm => ⟨m,p.mem_iff.mpr hm,fun _ => rfl⟩

theorem Geometry.perm {xs ys : List Nat} (geo : Geometry xs) (p : xs.Perm ys) : Geometry ys := by
  have eq := E19CensusInvariants.numerical_budgets (p.map E19CensusInvariants.sizeOfMask)
  exact ⟨p.nodup geo.distinct,fun m h => geo.bounded m (p.mem_iff.mpr h),
    fun m h => geo.size m (p.mem_iff.mpr h),
    fun m hm r hr => geo.linear m (p.mem_iff.mpr hm) r (p.mem_iff.mpr hr),eq.2 ▸ geo.budget⟩

private theorem fold_max_le (n z : Nat) (rows : List Nat) (lo : z ≤ n) (all : ∀ m ∈ rows, card m ≤ n) :
    rows.foldl (fun a m => max a (card m)) z ≤ n := by
  induction rows generalizing z with
  | nil => exact lo
  | cons m rows ih =>
    exact ih _ (Nat.max_le.mpr ⟨lo,all _ List.mem_cons_self⟩) (fun b hb => all b (.tail _ hb))

theorem ordered_legal {rows : List Nat} (geo : Geometry rows)
    (ordered : rows.Pairwise (fun x y => card y ≤ card x)) : Legal rows := by
  induction rows with
  | nil => exact .empty
  | cons m rows ih =>
    have tail := (List.pairwise_cons.mp ordered)
    have nd := List.nodup_cons.mp geo.distinct
    have cost : loss (m::rows) = card m * (card m - 1) / 2 - 1 + loss rows := by
      simp only [loss,List.map_cons,List.sum_cons,card]
    have bd := geo.budget
    rw [cost] at bd
    have smaller : Geometry rows :=
      ⟨nd.2,fun q h => geo.bounded q (.tail _ h),fun q h => geo.size q (.tail _ h),
       fun q h r hr => geo.linear q (.tail _ h) r (.tail _ hr),by omega⟩
    have size := geo.size m List.mem_cons_self
    apply Legal.extend (ih smaller tail.2) (geo.bounded _ List.mem_cons_self)
    · intro r hr
      exact geo.linear m List.mem_cons_self r (.tail _ hr) (fun eq => nd.1 (eq ▸ hr))
    · exact fold_max_le _ 3 rows size.1 tail.1
    · exact size.2
    · change loss rows + (card m * (card m - 1) / 2 - 1) ≤ 23
      rw [Nat.add_comm]
      exact bd

/-- Every finite linear family obeying the cardinality and loss bounds has
a legal census order, with the same incidences and no extra points. -/
theorem arrange {rows : List Nat} (geo : Geometry rows) :
    ∃ ordered, rows.Perm ordered ∧ Legal ordered := by
  let cmp : Nat → Nat → Bool := fun a b => decide (card b ≤ card a)
  let ordered := rows.mergeSort cmp
  have perm : rows.Perm ordered := (List.mergeSort_perm rows cmp).symm
  have sorted : ordered.Pairwise (fun x y => card y ≤ card x) := by
    have step (a b c : Nat) (h : cmp a b) (k : cmp b c) : cmp a c := by
      simp only [cmp,decide_eq_true_eq] at h k ⊢
      exact Nat.le_trans k h
    have total (a b : Nat) : cmp a b || cmp b a := by
      simp only [cmp,Bool.or_eq_true,decide_eq_true_eq]
      exact Nat.le_total _ _
    simpa only [cmp,decide_eq_true_eq] using List.pairwise_mergeSort step total rows
  exact ⟨ordered,perm,ordered_legal (geo.perm perm) sorted⟩

/-- Transfer a census theorem from sorted inputs to arbitrary lists of the same family. -/
theorem of_legal {catalog : Nat → List (List Nat)} {limit : Nat}
    (known : ∀ {zs : List Nat}, Legal zs → zs.Nodup → zs.length ≤ limit →
      ∃ p ∈ catalog zs.length, Equivalent 12 zs p)
    {rows : List Nat} (geo : Geometry rows) (short : rows.length ≤ limit) :
    ∃ p ∈ catalog rows.length, Equivalent 12 rows p := by
  obtain ⟨ordered,perm,legal⟩ := arrange geo
  have same := perm.length_eq
  obtain ⟨p,hp,iso⟩ := known legal (perm.nodup geo.distinct) (same ▸ short)
  exact ⟨p,same.symm ▸ hp,trans (perm_iso perm) iso⟩

theorem cover {rows : List Nat} (geo : Geometry rows) (catalog : Nat → List (List Nat))
    (depth : Nat) (short : rows.length ≤ depth) (start : [] ∈ catalog 0)
    (tables : ∀ i < depth, ∀ p ∈ catalog i, ∃ edges,
      E19CensusAdvance.regular p = true ∧ checked p (catalog (i+1)) edges = true) :
    ∃ p ∈ catalog rows.length, Equivalent 12 rows p := by
  exact of_legal (fun legal nd len => represented catalog depth start tables legal nd len) geo short

end E19CensusOrder
#print axioms E19CensusOrder.Geometry.perm
#print axioms E19CensusOrder.ordered_legal
#print axioms E19CensusOrder.arrange
#print axioms E19CensusOrder.of_legal
#print axioms E19CensusOrder.cover
