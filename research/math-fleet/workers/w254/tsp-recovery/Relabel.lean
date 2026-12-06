import OMAStatements.S_mo_515627

namespace OMA.TspRecovery
open OMA.S_mo_515627

theorem pathCost_map (w : Nat → Nat → ℝ) (f : Nat → Nat) (t : List Nat) :
    pathCost w (t.map f) = pathCost (fun i j => w (f i) (f j)) t := by
  match t with
  | [] => rfl
  | [_] => rfl
  | x :: y :: ys =>
    change w (f x) (f y) + pathCost w ((y::ys).map f) =
      w (f x) (f y) + pathCost (fun i j => w (f i) (f j)) (y::ys)
    rw [pathCost_map w f (y::ys)]

theorem pathCost_congr_on (w w' : Nat → Nat → ℝ) (t : List Nat)
    (agree : ∀ i ∈ t, ∀ j ∈ t, w i j = w' i j) : pathCost w t = pathCost w' t := by
  match t with
  | [] => rfl
  | [_] => rfl
  | x :: y :: ys =>
    change w x y + pathCost w (y::ys) = w' x y + pathCost w' (y::ys)
    rw [agree x (by simp) y (by simp), pathCost_congr_on w w' (y::ys)
      (fun i hi j hj => agree i (List.mem_cons_of_mem _ hi) j (List.mem_cons_of_mem _ hj))]

theorem pathCost_congr_range {k : Nat} (w w' : Nat → Nat → ℝ) {t : List Nat}
    (order : t.Perm (List.range k)) (agree : ∀ i j, i < k → j < k → w i j = w' i j) :
    pathCost w t = pathCost w' t :=
  pathCost_congr_on w w' t (fun i hi j hj =>
    agree i j (List.mem_range.mp (order.mem_iff.mp hi)) (List.mem_range.mp (order.mem_iff.mp hj)))

theorem admissiblePath_congr {k : Nat} (w w' : Nat → Nat → ℝ) (t : List Nat)
    (agree : ∀ i j, i < k → j < k → w i j = w' i j) :
    admissiblePath k w t ↔ admissiblePath k w' t := by
  constructor
  · intro h
    refine ⟨h.1,?_⟩
    intro s hs
    rw [← pathCost_congr_range w w' h.1 agree,← pathCost_congr_range w w' hs agree]
    exact h.2 s hs
  · intro h
    refine ⟨h.1,?_⟩
    intro s hs
    rw [pathCost_congr_range w w' h.1 agree,pathCost_congr_range w w' hs agree]
    exact h.2 s hs

theorem undirected_agree_on_range {k : Nat} (w w' : Nat → Nat → ℝ)
    (agree : ∀ i j, i < k → j < k → w i j = w' i j) (i j : Nat) (hi : i < k) (hj : j < k) :
    undirected w i j = undirected w' i j :=
  agree _ _ (Nat.lt_of_le_of_lt (Nat.min_le_left i j) hi) (Nat.max_lt.mpr ⟨hi,hj⟩)

theorem relabel_optimal {k : Nat} (U : List Nat) (len : U.length = k)
    (nodup : U.Nodup) (w : Nat → Nat → ℝ) (symm : ∀ i j, w i j = w j i)
    (t : List Nat) (h : admissiblePath k
      (undirected (fun i j => w (U[i]?.getD 0) (U[j]?.getD 0))) t) :
    (t.map (fun i => U[i]?.getD 0)).Perm U ∧
      ∀ s, s.Perm U → pathCost w (t.map (fun i => U[i]?.getD 0)) ≤ pathCost w s := by
  let f := fun i : Nat => U[i]?.getD 0
  let g := fun v : Nat => U.idxOf v
  have rangeMap : (List.range k).map f = U := by
    apply List.ext_getElem (by simp [len])
    intro i hi hu
    simp only [List.getElem_map,List.getElem_range,f,List.getElem?_eq_getElem hu,Option.getD_some]
  have rightInv (i : Nat) (hi : i ∈ List.range k) : g (f i) = i := by
    have hl : i < U.length := len ▸ List.mem_range.mp hi
    simpa only [f,g,List.getElem?_eq_getElem hl,Option.getD_some] using nodup.idxOf_getElem i hl
  have leftInv (v : Nat) (hv : v ∈ U) : f (g v) = v := by
    have hl := List.idxOf_lt_length_of_mem hv
    simpa only [f,g,List.getElem?_eq_getElem hl,Option.getD_some] using List.getElem_idxOf hl
  have labels : U.map g = List.range k := by
    calc
      U.map g = ((List.range k).map f).map g := congrArg (List.map g) rangeMap.symm
      _ = (List.range k).map id := by
        rw [List.map_map]
        exact List.map_congr_left rightInv
      _ = _ := List.map_id _
  have weights : undirected (fun i j => w (f i) (f j)) = fun i j => w (f i) (f j) := by
    funext i j
    rcases Nat.le_total i j with hle | hle
    · simp only [undirected,Nat.min_eq_left hle,Nat.max_eq_right hle]
    · simpa only [undirected,Nat.min_eq_right hle,Nat.max_eq_left hle] using symm (f j) (f i)
  refine ⟨?_,?_⟩
  · change (t.map f).Perm U
    rw [← rangeMap]
    exact h.1.map f
  · intro s hs
    have back : (s.map g).map f = s := by
      calc
        _ = s.map id := by
          rw [List.map_map]
          exact List.map_congr_left (fun v hv => leftInv v (hs.mem_iff.mp hv))
        _ = _ := List.map_id _
    have order : (s.map g).Perm (List.range k) := labels ▸ hs.map g
    have le := h.2 (s.map g) order
    change pathCost (undirected (fun i j => w (f i) (f j))) t ≤
      pathCost (undirected (fun i j => w (f i) (f j))) (s.map g) at le
    rw [weights,← pathCost_map w f t,← pathCost_map w f (s.map g),back] at le
    exact le

end OMA.TspRecovery
