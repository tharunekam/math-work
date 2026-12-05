import OrderedCover
import OddCofaceCount

/-! A local ordering criterion for arbitrarily large ridge covers. -/
namespace W112.LocalCover

open OMA.S_mo_364725 OMA.R_mo_364725_R2 W112.RelativeChains W112.CoverProjection
open W112.ExteriorCut W112.OrderedCover

variable {m n : ℕ}

def near (P : Family m) (r : Face m) : Family m := P.filter (fun s => (s \ r).card ≤ 2)

private theorem close_of_sub {r s : Face m} {v w : Fin m} (sub : s ⊆ insert w (insert v r)) :
    (s \ r).card ≤ 2 := by
  have ss : s \ r ⊆ {w,v} := by
    intro i hi
    obtain ⟨hm,nr⟩ := Finset.mem_sdiff.mp hi
    rcases Finset.mem_insert.mp (sub hm) with eq | more
    · exact Finset.mem_insert.mpr (Or.inl eq)
    · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr ((Finset.mem_insert.mp more).resolve_right nr)))
  calc
    _ ≤ ({w,v} : Face m).card := Finset.card_le_card ss
    _ ≤ 2 := by by_cases eq:w=v <;> simp [eq]

private theorem promote_allowed {P : Family m} {r : Face m} {v : Fin m}
    (h : Allowed (near P r) r v) : Allowed P r v := by
  refine ⟨h.1,?_⟩
  intro s hs sub
  have two := close_of_sub (sub.trans (Finset.subset_insert v (insert v r)))
  exact h.2 s (Finset.mem_filter.mpr ⟨hs,two⟩) sub

private theorem promote_edge {P : Family m} {r : Face m} {v w : Fin m}
    (h : GoodEdge (near P r) r v w) : GoodEdge P r v w := by
  obtain ⟨vw,av,aw,good⟩ := h
  exact ⟨vw,promote_allowed av,promote_allowed aw,
    fun s hs sub => good s (Finset.mem_filter.mpr ⟨hs,close_of_sub sub⟩) sub⟩

private theorem near_step {P : Family m} {r : Face m} (hr : r.card=n)
    (fresh : r ∉ P) (deg : ∀ s ∈ P, s.card=n) (few : (near P r).card+2 ≤ m-n) :
    Joined P r ∧ ∃ a, Allowed P r a := by
  let L := near P r
  have sub : L ⊆ P := Finset.filter_subset _ _
  have nr : r ∉ L := fun h => fresh (sub h)
  have degL (s : Face m) (hs : s ∈ L) : s.card=n := deg s (sub hs)
  have joined := joined_of_small hr nr degL few
  constructor
  · intro v w av aw
    have pv : Allowed L r v := ⟨av.1,fun s hs => av.2 s (sub hs)⟩
    have pw : Allowed L r w := ⟨aw.1,fun s hs => aw.2 s (sub hs)⟩
    have lift {u x : Fin m} (path : Relation.ReflTransGen (GoodEdge L r) u x) :
        Relation.ReflTransGen (GoodEdge P r) u x := by
      induction path with
      | refl => exact .refl
      | tail _ e ih => exact ih.tail (promote_edge e)
    exact lift (joined v w pv pw)
  · have degrees (s : Face m) (hs : s ∈ insert r L) : s.card=n := by
      rcases Finset.mem_insert.mp hs with rfl | old
      · exact hr
      · exact degL _ old
    have bound : (insert r L).card ≤ m-n := by
      rw [Finset.card_insert_of_notMem nr]
      change L.card+2 ≤ m-n at few
      omega
    obtain ⟨a,ar,only⟩ := W112.BoundaryCut.exists_private_coface (insert r L) degrees bound (Finset.mem_insert_self _ _)
    exact ⟨a,promote_allowed ⟨ar,fun s hs st => nr ((only s (Finset.mem_insert_of_mem hs) st) ▸ hs)⟩⟩

/-- Degeneracy is expressed by the usual nonempty-induced-subfamily condition
on the graph joining ridges at Johnson distance at most two. -/
def LocallySparse (R : Family m) (n : ℕ) : Prop :=
  ∀ Q : Family m, Q ⊆ R → Q.Nonempty → ∃ r ∈ Q, (near (Q.erase r) r).card+2 ≤ m-n

theorem pivot_order_of_local_bound {R : Family m} (degree : ∀ r ∈ R, r.card=n)
    (sparse : LocallySparse R n) : PivotOrder R := by
  classical
  have build (k : ℕ) : ∀ Q : Family m, Q ⊆ R → Q.card≤k → PivotOrder Q := by
    induction k with
    | zero =>
      intro Q _ size
      have eq : Q=∅ := Finset.card_eq_zero.mp (by omega)
      rw [eq]
      exact .empty
    | succ k ih =>
      intro Q sub bound
      by_cases empty : Q=∅
      · rw [empty]
        exact .empty
      · obtain ⟨r,hr,few⟩ := sparse Q sub (Finset.nonempty_iff_ne_empty.mpr empty)
        have old : Q.erase r ⊆ R := (Finset.erase_subset _ _).trans sub
        have size : (Q.erase r).card≤k := by rw [Finset.card_erase_of_mem hr]; omega
        obtain ⟨joined,pivot⟩ := near_step (degree r (sub hr)) (Finset.notMem_erase _ _) (fun s hs => degree s (old hs)) few
        have new := PivotOrder.insert (ih _ old size) joined pivot
        simpa only [Finset.insert_erase hr] using new
  exact build R.card R Finset.Subset.rfl (le_refl _)

theorem registered_extension_of_local_cover {X R : Family m} (hn : 0<n)
    (hX : IsComplex X) (hd : HasDim X n) (verts : ∀ v : Fin m, {v} ∈ X)
    (ac : Acyclic X) (degree : ∀ r ∈ R, r.card=n) (sparse : LocallySparse R n)
    (unused : ∀ r ∈ R, ∀ v : Fin m, v ∉ r → insert v r ∉ X)
    (cover : Covered X R n) :
    ∃ Y : Family m, X ⊆ Y ∧ IsComplex Y ∧ HasDim Y n ∧ Acyclic Y ∧
      ∀ s : Face m, s.card=n → s ∈ Y := by
  cases n with
  | zero => omega
  | succ k =>
    cases k with
    | zero => exact dimension_one X hX hd verts ac
    | succ p =>
      obtain ⟨t,_,ht⟩ := hd.1
      obtain ⟨a,_⟩ := Finset.card_pos.mp (by omega : 0<t.card)
      exact extend_of_pivot_order hX hd ac a (pivot_order_of_local_bound degree sparse)
        degree unused cover

end W112.LocalCover
