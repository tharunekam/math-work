import SevenColumns

namespace E19Seven

theorem distinctRows_of_nodup (xs : List Nat) (h : xs.Nodup) : distinctRows xs=xs := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    obtain ⟨absent,tail⟩ := List.nodup_cons.mp h
    simp [distinctRows,absent,ih tail]

private theorem filtered_image_distinct (ps : List Nat) (fn : Nat → Nat) (keep : Nat → Bool)
    (distinct : ps.Nodup)
    (inj : ∀ x∈ps,∀ y∈ps, fn x=fn y → keep (fn x)=true → x=y) :
    ((ps.map fn).filter keep).Nodup := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    have nd := List.nodup_cons.mp distinct
    have sub : ((ps.map fn).filter keep).Nodup := ih nd.2
      (fun x hx y hy => inj x (by simp [hx]) y (by simp [hy]))
    cases h : keep (fn p) with
    | false => simpa [h] using sub
    | true =>
      simp only [List.map_cons,List.filter_cons,h,if_true,List.nodup_cons]
      refine ⟨?_,sub⟩
      intro found
      obtain ⟨y,hy,eq⟩ := List.mem_map.mp (List.mem_filter.mp found).1
      have same := inj p (by simp) y (by simp [hy]) eq.symm h
      exact nd.1 (same.symm ▸ hy)

theorem high_has_pair (r : Nat) (h : r∈highSites) : ∃ q,q∈pairCells r := by
  have pos := (List.mem_filter.mp h).2
  cases eq : pairCells r with
  | nil => simp [eq] at pos
  | cons q _ => exact ⟨q,by simp⟩

/-- Linearity ensures each multi-line point signature occurs only once,
so removing duplicate types in the exact-cover search loses no point. -/
theorem intersection_multiset (ps : List Nat) (fn : Nat → Nat) (distinct : ps.Nodup)
    (linear : ∀ x∈ps, ∀ y∈ps, ∀ q, q∈pairCells (fn x) → q∈pairCells (fn y) → x=y) :
    intersectionTypes ps fn = (ps.map fn).filter (fun x => decide (x∈highSites)) := by
  apply distinctRows_of_nodup
  apply filtered_image_distinct ps fn _ distinct
  intro x hx y hy eq keep
  obtain ⟨q,hit⟩ := high_has_pair _ (of_decide_eq_true keep)
  exact linear x hx y hy q hit (eq ▸ hit)

end E19Seven
#print axioms E19Seven.intersection_multiset
