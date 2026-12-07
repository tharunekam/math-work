import RectangleBound
import FiniteCount

namespace Erdos28.Rectangle

private def pairs (D : List Nat) := D.flatMap fun x => D.map fun y => (x,y)
private def psum (v : Nat × Nat) := v.1 + v.2
private def hits (D : List Nat) (s : Nat) := (pairs D).filter fun xy => psum xy == s

private theorem mem_pairs {D : List Nat} {x y : Nat} :
    (x,y) ∈ pairs D ↔ x ∈ D ∧ y ∈ D := by simp [pairs]
private theorem mem_hits {D : List Nat} {x y s : Nat} :
    (x,y) ∈ hits D s ↔ x ∈ D ∧ y ∈ D ∧ x+y=s := by
  simp [hits, mem_pairs, psum, and_assoc]

private theorem nodup_pairs {D : List Nat} (nd : D.Nodup) : (pairs D).Nodup := by
  apply List.pairwise_flatMap.mpr
  constructor
  · intro x _
    exact nd.map _ (fun _ _ neq eq => neq (congrArg Prod.snd eq))
  · apply nd.imp_of_mem
    intro a b _ _ ne x hx y hy e
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hy
    exact ne (congrArg Prod.fst e)

private theorem hit_length (D : List Nat) (s : Nat) :
    (hits D s).length = (FiniteCount.sums D D).count s := by
  have e : FiniteCount.sums D D = (pairs D).map psum := by
    simp [FiniteCount.sums, pairs, psum, List.map_flatMap, List.map_map, Function.comp_def]
  rw [e, List.count_eq_length_filter, List.filter_map, List.length_map]
  rfl

private theorem argmax (f : Nat → Nat) (N : Nat) :
    ∃ s ≤ N, ∀ t ≤ N, f t ≤ f s := by
  induction N with
  | zero =>
    refine ⟨0, by decide, fun t h => ?_⟩
    have ht : t = 0 := by omega
    rw [ht]
    exact Nat.le_refl _
  | succ N ih =>
    obtain ⟨s, hs, h⟩ := ih
    by_cases hnew : f s ≤ f (N+1)
    · refine ⟨N+1, Nat.le_refl _, fun t ht => ?_⟩
      by_cases hle : t ≤ N
      · exact Nat.le_trans (h t hle) hnew
      · obtain rfl : t = N+1 := by omega
        exact Nat.le_refl _
    · refine ⟨s, by omega, fun t ht => ?_⟩
      by_cases hle : t ≤ N
      · exact h t hle
      · obtain rfl : t = N+1 := by omega
        omega

private theorem two_mem_length {α : Type} {x y : α} (ne : x ≠ y) (l : List α)
    (hx : x ∈ l) (hy : y ∈ l) : 2 ≤ l.length := by
  cases l with
  | nil => simp at hx
  | cons a l =>
    cases l with
    | nil => simp at hx hy; exact (ne (hx.trans hy.symm)).elim
    | cons => simp

/-- Every nonempty duplicate-free digit list supplies its local maximal fiber
and the two counting bounds required by the global rectangle theorem. -/
theorem ofDigits {B : Nat} (D : List Nat) (nonempty : D ≠ []) (nd : D.Nodup)
    (bounded : ∀ x ∈ D, x < B) :
    ∃ b : Block B, b.size = D.length ∧ ∀ d, b.accepts d ↔ d ∈ D := by
  let P s := (hits D s).length
  obtain ⟨s, _, top⟩ := argmax P (2*B)
  have cap (t : Nat) : P t ≤ P s := by
    by_cases ht : t ≤ 2*B
    · exact top t ht
    · have empty : hits D t = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro v hv he
        rcases v with ⟨x,y⟩
        obtain ⟨hx, hy⟩ := mem_pairs.mp hv
        have := bounded _ hx
        have := bounded _ hy
        have en : x+y=t := by simpa [psum] using he
        omega
      simp [P, empty]
  obtain ⟨a, ha⟩ : ∃ a, a ∈ D := by cases D with | nil => contradiction | cons a l => exact ⟨a, by simp⟩
  have pos : 0 < P s := by
    have mem := mem_hits.mpr (show a ∈ D ∧ a ∈ D ∧ a+a=a+a from ⟨ha, ha, rfl⟩)
    have z : (hits D (a+a)).length > 0 := List.length_pos_of_mem mem
    exact Nat.lt_of_lt_of_le z (cap _)
  have swap (hsize : 1 < D.length) : 2 ≤ P s := by
    obtain ⟨x,y,hx,hy,ne⟩ : ∃ x y, x∈D ∧ y∈D ∧ x≠y := by
      cases D with
      | nil => contradiction
      | cons x l =>
        cases l with
        | nil => simp at hsize
        | cons y tl =>
          refine ⟨x,y,by simp,by simp,?_⟩
          intro eq
          exact (List.nodup_cons.mp nd).1 (by simp [eq])
    have hxy : (x,y) ∈ hits D (x+y) := mem_hits.mpr ⟨hx,hy,rfl⟩
    have hyx : (y,x) ∈ hits D (x+y) := mem_hits.mpr ⟨hy,hx,Nat.add_comm _ _⟩
    have dist : (x,y) ≠ (y,x) := fun e => ne (congrArg Prod.fst e)
    exact Nat.le_trans (two_mem_length dist _ hxy hyx) (cap _)
  let F := hits D s
  let v (i : Nat) : Nat × Nat := F[i]?.getD (0,0)
  have entry (i : Nat) (hi : i < P s) : v i = F[i]'hi := by
    change F[i]?.getD (0,0) = F[i]'hi
    rw [List.getElem?_eq_getElem (show i < F.length from hi)]
    rfl
  have spec (i : Nat) (hi : i < P s) : (v i).1 ∈ D ∧ (v i).2 ∈ D ∧ (v i).1 + (v i).2 = s := by
    apply mem_hits.mp
    rw [entry i hi]
    exact List.getElem_mem hi
  have noRep : F.Nodup := (nodup_pairs nd).filter _
  have inj (i j : Nat) (hi : i < P s) (hj : j < P s) (e : (v i).1 = (v j).1) : i=j := by
    have ei := (spec i hi).2.2
    have ej := (spec j hj).2.2
    have full : v i = v j := Prod.ext e (by omega)
    rw [entry i hi, entry j hj] at full
    by_cases hij : i = j
    · exact hij
    · rcases Nat.lt_or_gt_of_ne hij with lt | gt
      · exact ((List.pairwise_iff_getElem.mp noRep i j hi hj lt) full).elim
      · exact ((List.pairwise_iff_getElem.mp noRep j i hj hi gt) full.symm).elim
  refine ⟨{ accepts := fun x => x ∈ D, size := D.length, peak := P s, sum := s,
            left := fun i => (v i).1, right := fun i => (v i).2,
            peak_pos := pos, localCount := FiniteCount.localCounting D bounded ?_,
            twoChoices := swap, fiber := ?_, distinct := inj }, rfl, fun _ => Iff.rfl⟩
  · intro j
    rw [← hit_length]
    exact cap j
  · intro i hi
    obtain ⟨h1, h2, eq⟩ := spec i hi
    exact ⟨bounded _ h1, h1, h2, bounded _ h2, eq⟩

#print axioms ofDigits
end Erdos28.Rectangle
