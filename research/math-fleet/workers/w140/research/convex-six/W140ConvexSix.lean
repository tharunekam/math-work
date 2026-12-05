import W140ConvexMiddle

/-! A strictly convex six-set forces a forbidden chain or a pair of joined chains. -/

namespace W140Convex
open W126Planar

private theorem filterIn {a f : Vertex} {mid : List Vertex}
    (sub : mid.Sublist (List.finRange 15))
    (bounds : ∀ x ∈ mid, (a < x && x < f) = true) :
    mid.Sublist ((List.finRange 15).filter (fun x => a < x && x < f)) := by
  have h := List.Sublist.filter (fun x => a < x && x < f) sub
  have same := List.filter_eq_self.mpr bounds
  rw [same] at h
  exact h

private theorem reachesOf {p : Points} {a f : Vertex} {mid : List Vertex} {color : Bool}
    (sub : mid.Sublist (List.finRange 15))
    (bounds : ∀ x ∈ mid, (a < x && x < f) = true)
    (signs : chain (positive p) color (a :: mid ++ [f]) = true) :
    reaches p color mid.length a f = true :=
  List.any_eq_true.mpr ⟨mid, mem_choose_length (filterIn sub bounds), signs⟩

private theorem inheritedOrder {xs ys : List Vertex}
    (sub : xs.Sublist ys) (order : ys.Pairwise (fun x y => x < y)) :
    xs.Pairwise (fun x y => x < y) := by
  induction sub with
  | slnil => exact .nil
  | cons a h ih => exact ih (List.pairwise_cons.mp order).2
  | cons_cons a h ih =>
    have rest := List.pairwise_cons.mp order
    exact List.pairwise_cons.mpr ⟨fun b hb => rest.1 b (h.subset hb), ih rest.2⟩

private theorem sixInterior {p : Points} (r : Realizes p) (a b c d e f : Vertex)
    (sub : [a,b,c,d,e,f].Sublist (List.finRange 15)) :
    W126Triangle.HasInterior p [a,b,c,d,e,f] := by
  classical
  apply Classical.byContradiction
  intro noInside
  have sorted := inheritedOrder sub (by decide +kernel)
  have ordera := List.pairwise_cons.mp sorted
  have taila := ordera.2
  have ltab : a < b := ordera.1 b (by simp)
  have ltac : a < c := ordera.1 c (by simp)
  have ltad : a < d := ordera.1 d (by simp)
  have ltae : a < e := ordera.1 e (by simp)
  have orderb := List.pairwise_cons.mp taila
  have tailb := orderb.2
  have ltbf : b < f := orderb.1 f (by simp)
  have orderc := List.pairwise_cons.mp tailb
  have tailc := orderc.2
  have ltcf : c < f := orderc.1 f (by simp)
  have orderd := List.pairwise_cons.mp tailc
  have taild := orderd.2
  have ltdf : d < f := orderd.1 f (by simp)
  have ordere := List.pairwise_cons.mp taild
  have ltef : e < f := ordere.1 f (by simp)
  have qabcd := fourMiddle r sub noInside (show [a,b,c,d].Sublist [a,b,c,d,e,f] from .cons_cons a (.cons_cons b (.cons_cons c (.cons_cons d (.cons e (.cons f (.slnil)))))))
  have qabce := fourMiddle r sub noInside (show [a,b,c,e].Sublist [a,b,c,d,e,f] from .cons_cons a (.cons_cons b (.cons_cons c (.cons d (.cons_cons e (.cons f (.slnil)))))))
  have qabcf := fourMiddle r sub noInside (show [a,b,c,f].Sublist [a,b,c,d,e,f] from .cons_cons a (.cons_cons b (.cons_cons c (.cons d (.cons e (.cons_cons f (.slnil)))))))
  have qabde := fourMiddle r sub noInside (show [a,b,d,e].Sublist [a,b,c,d,e,f] from .cons_cons a (.cons_cons b (.cons c (.cons_cons d (.cons_cons e (.cons f (.slnil)))))))
  have qabdf := fourMiddle r sub noInside (show [a,b,d,f].Sublist [a,b,c,d,e,f] from .cons_cons a (.cons_cons b (.cons c (.cons_cons d (.cons e (.cons_cons f (.slnil)))))))
  have qabef := fourMiddle r sub noInside (show [a,b,e,f].Sublist [a,b,c,d,e,f] from .cons_cons a (.cons_cons b (.cons c (.cons d (.cons_cons e (.cons_cons f (.slnil)))))))
  have qacde := fourMiddle r sub noInside (show [a,c,d,e].Sublist [a,b,c,d,e,f] from .cons_cons a (.cons b (.cons_cons c (.cons_cons d (.cons_cons e (.cons f (.slnil)))))))
  have qacdf := fourMiddle r sub noInside (show [a,c,d,f].Sublist [a,b,c,d,e,f] from .cons_cons a (.cons b (.cons_cons c (.cons_cons d (.cons e (.cons_cons f (.slnil)))))))
  have qacef := fourMiddle r sub noInside (show [a,c,e,f].Sublist [a,b,c,d,e,f] from .cons_cons a (.cons b (.cons_cons c (.cons d (.cons_cons e (.cons_cons f (.slnil)))))))
  have qadef := fourMiddle r sub noInside (show [a,d,e,f].Sublist [a,b,c,d,e,f] from .cons_cons a (.cons b (.cons c (.cons_cons d (.cons_cons e (.cons_cons f (.slnil)))))))
  have qbcde := fourMiddle r sub noInside (show [b,c,d,e].Sublist [a,b,c,d,e,f] from .cons a (.cons_cons b (.cons_cons c (.cons_cons d (.cons_cons e (.cons f (.slnil)))))))
  have qbcdf := fourMiddle r sub noInside (show [b,c,d,f].Sublist [a,b,c,d,e,f] from .cons a (.cons_cons b (.cons_cons c (.cons_cons d (.cons e (.cons_cons f (.slnil)))))))
  have qbcef := fourMiddle r sub noInside (show [b,c,e,f].Sublist [a,b,c,d,e,f] from .cons a (.cons_cons b (.cons_cons c (.cons d (.cons_cons e (.cons_cons f (.slnil)))))))
  have qbdef := fourMiddle r sub noInside (show [b,d,e,f].Sublist [a,b,c,d,e,f] from .cons a (.cons_cons b (.cons c (.cons_cons d (.cons_cons e (.cons_cons f (.slnil)))))))
  have qcdef := fourMiddle r sub noInside (show [c,d,e,f].Sublist [a,b,c,d,e,f] from .cons a (.cons b (.cons_cons c (.cons_cons d (.cons_cons e (.cons_cons f (.slnil)))))))
  have mabc : positive p a b c = positive p a b f := qabcf.1
  have mabd : positive p a b d = positive p a b f := qabdf.1
  have mabe : positive p a b e = positive p a b f := qabef.1
  have macd : positive p a c d = positive p a c f := qacdf.1
  have mace : positive p a c e = positive p a c f := qacef.1
  have made : positive p a d e = positive p a d f := qadef.1
  have mbcd : positive p b c d = positive p a c f := (qbcdf.1).trans (qabcf.2.symm)
  have mbce : positive p b c e = positive p a c f := (qbcef.1).trans (qabcf.2.symm)
  have mbcf : positive p b c f = positive p a c f := qabcf.2.symm
  have mbde : positive p b d e = positive p a d f := (qbdef.1).trans (qabdf.2.symm)
  have mbdf : positive p b d f = positive p a d f := qabdf.2.symm
  have mbef : positive p b e f = positive p a e f := qabef.2.symm
  have mcde : positive p c d e = positive p a d f := (qcdef.1).trans (qacdf.2.symm)
  have mcdf : positive p c d f = positive p a d f := qacdf.2.symm
  have mcef : positive p c e f = positive p a e f := qacef.2.symm
  have mdef : positive p d e f = positive p a e f := qadef.2.symm
  cases hb : positive p a b f with
  | false =>
    cases hc : positive p a c f with
    | false =>
      cases hd : positive p a d f with
      | false =>
        cases he : positive p a e f with
        | false =>
          have forbid := r.noNegativeSix [a,b,c,d,e,f] ((show [a,b,c,d,e,f].Sublist [a,b,c,d,e,f] from .cons_cons a (.cons_cons b (.cons_cons c (.cons_cons d (.cons_cons e (.cons_cons f (.slnil))))))).trans sub) rfl
          have yes : chain (positive p) false [a,b,c,d,e,f] = true := by
            simp [chain, mabc, mbcd, mcde, mdef, hb, hc, hd, he]
          exact Bool.false_ne_true (forbid.symm.trans yes)
        | true =>
          have no : reaches p false 3 a f = true := by
            apply reachesOf (mid := [b,c,d]) ((show [b,c,d].Sublist [a,b,c,d,e,f] from .cons a (.cons_cons b (.cons_cons c (.cons_cons d (.cons e (.cons f (.slnil))))))).trans sub)
            · intro x hx
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
              rcases hx with rfl | rfl | rfl
              · simp [ltab, ltbf]
              · simp [ltac, ltcf]
              · simp [ltad, ltdf]
            · change chain (positive p) false [a,b,c,d,f] = true
              simp [chain, mabc, mbcd, mcdf, hb, hc, hd]
          have yes : reaches p true 1 a f = true := by
            apply reachesOf (mid := [e]) ((show [e].Sublist [a,b,c,d,e,f] from .cons a (.cons b (.cons c (.cons d (.cons_cons e (.cons f (.slnil))))))).trans sub)
            · intro x hx
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
              rcases hx with rfl
              simp [ltae, ltef]
            · change chain (positive p) true [a,e,f] = true
              simp [chain, he]
          exact r.noJoined a f ((show [a,f].Sublist [a,b,c,d,e,f] from .cons_cons a (.cons b (.cons c (.cons d (.cons e (.cons_cons f (.slnil))))))).trans sub) (Or.inr ⟨no, yes⟩)
      | true =>
        cases he : positive p a e f with
        | false =>
          have no : reaches p false 3 a f = true := by
            apply reachesOf (mid := [b,c,e]) ((show [b,c,e].Sublist [a,b,c,d,e,f] from .cons a (.cons_cons b (.cons_cons c (.cons d (.cons_cons e (.cons f (.slnil))))))).trans sub)
            · intro x hx
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
              rcases hx with rfl | rfl | rfl
              · simp [ltab, ltbf]
              · simp [ltac, ltcf]
              · simp [ltae, ltef]
            · change chain (positive p) false [a,b,c,e,f] = true
              simp [chain, mabc, mbce, mcef, hb, hc, he]
          have yes : reaches p true 1 a f = true := by
            apply reachesOf (mid := [d]) ((show [d].Sublist [a,b,c,d,e,f] from .cons a (.cons b (.cons c (.cons_cons d (.cons e (.cons f (.slnil))))))).trans sub)
            · intro x hx
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
              rcases hx with rfl
              simp [ltad, ltdf]
            · change chain (positive p) true [a,d,f] = true
              simp [chain, hd]
          exact r.noJoined a f ((show [a,f].Sublist [a,b,c,d,e,f] from .cons_cons a (.cons b (.cons c (.cons d (.cons e (.cons_cons f (.slnil))))))).trans sub) (Or.inr ⟨no, yes⟩)
        | true =>
          have no : reaches p false 2 a f = true := by
            apply reachesOf (mid := [b,c]) ((show [b,c].Sublist [a,b,c,d,e,f] from .cons a (.cons_cons b (.cons_cons c (.cons d (.cons e (.cons f (.slnil))))))).trans sub)
            · intro x hx
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
              rcases hx with rfl | rfl
              · simp [ltab, ltbf]
              · simp [ltac, ltcf]
            · change chain (positive p) false [a,b,c,f] = true
              simp [chain, mabc, mbcf, hb, hc]
          have yes : reaches p true 2 a f = true := by
            apply reachesOf (mid := [d,e]) ((show [d,e].Sublist [a,b,c,d,e,f] from .cons a (.cons b (.cons c (.cons_cons d (.cons_cons e (.cons f (.slnil))))))).trans sub)
            · intro x hx
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
              rcases hx with rfl | rfl
              · simp [ltad, ltdf]
              · simp [ltae, ltef]
            · change chain (positive p) true [a,d,e,f] = true
              simp [chain, made, mdef, hd, he]
          exact r.noJoined a f ((show [a,f].Sublist [a,b,c,d,e,f] from .cons_cons a (.cons b (.cons c (.cons d (.cons e (.cons_cons f (.slnil))))))).trans sub) (Or.inl ⟨no, yes⟩)
    | true =>
      cases hd : positive p a d f with
      | false =>
        cases he : positive p a e f with
        | false =>
          have no : reaches p false 3 a f = true := by
            apply reachesOf (mid := [b,d,e]) ((show [b,d,e].Sublist [a,b,c,d,e,f] from .cons a (.cons_cons b (.cons c (.cons_cons d (.cons_cons e (.cons f (.slnil))))))).trans sub)
            · intro x hx
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
              rcases hx with rfl | rfl | rfl
              · simp [ltab, ltbf]
              · simp [ltad, ltdf]
              · simp [ltae, ltef]
            · change chain (positive p) false [a,b,d,e,f] = true
              simp [chain, mabd, mbde, mdef, hb, hd, he]
          have yes : reaches p true 1 a f = true := by
            apply reachesOf (mid := [c]) ((show [c].Sublist [a,b,c,d,e,f] from .cons a (.cons b (.cons_cons c (.cons d (.cons e (.cons f (.slnil))))))).trans sub)
            · intro x hx
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
              rcases hx with rfl
              simp [ltac, ltcf]
            · change chain (positive p) true [a,c,f] = true
              simp [chain, hc]
          exact r.noJoined a f ((show [a,f].Sublist [a,b,c,d,e,f] from .cons_cons a (.cons b (.cons c (.cons d (.cons e (.cons_cons f (.slnil))))))).trans sub) (Or.inr ⟨no, yes⟩)
        | true =>
          have no : reaches p false 2 a f = true := by
            apply reachesOf (mid := [b,d]) ((show [b,d].Sublist [a,b,c,d,e,f] from .cons a (.cons_cons b (.cons c (.cons_cons d (.cons e (.cons f (.slnil))))))).trans sub)
            · intro x hx
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
              rcases hx with rfl | rfl
              · simp [ltab, ltbf]
              · simp [ltad, ltdf]
            · change chain (positive p) false [a,b,d,f] = true
              simp [chain, mabd, mbdf, hb, hd]
          have yes : reaches p true 2 a f = true := by
            apply reachesOf (mid := [c,e]) ((show [c,e].Sublist [a,b,c,d,e,f] from .cons a (.cons b (.cons_cons c (.cons d (.cons_cons e (.cons f (.slnil))))))).trans sub)
            · intro x hx
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
              rcases hx with rfl | rfl
              · simp [ltac, ltcf]
              · simp [ltae, ltef]
            · change chain (positive p) true [a,c,e,f] = true
              simp [chain, mace, mcef, hc, he]
          exact r.noJoined a f ((show [a,f].Sublist [a,b,c,d,e,f] from .cons_cons a (.cons b (.cons c (.cons d (.cons e (.cons_cons f (.slnil))))))).trans sub) (Or.inl ⟨no, yes⟩)
      | true =>
        cases he : positive p a e f with
        | false =>
          have no : reaches p false 2 a f = true := by
            apply reachesOf (mid := [b,e]) ((show [b,e].Sublist [a,b,c,d,e,f] from .cons a (.cons_cons b (.cons c (.cons d (.cons_cons e (.cons f (.slnil))))))).trans sub)
            · intro x hx
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
              rcases hx with rfl | rfl
              · simp [ltab, ltbf]
              · simp [ltae, ltef]
            · change chain (positive p) false [a,b,e,f] = true
              simp [chain, mabe, mbef, hb, he]
          have yes : reaches p true 2 a f = true := by
            apply reachesOf (mid := [c,d]) ((show [c,d].Sublist [a,b,c,d,e,f] from .cons a (.cons b (.cons_cons c (.cons_cons d (.cons e (.cons f (.slnil))))))).trans sub)
            · intro x hx
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
              rcases hx with rfl | rfl
              · simp [ltac, ltcf]
              · simp [ltad, ltdf]
            · change chain (positive p) true [a,c,d,f] = true
              simp [chain, macd, mcdf, hc, hd]
          exact r.noJoined a f ((show [a,f].Sublist [a,b,c,d,e,f] from .cons_cons a (.cons b (.cons c (.cons d (.cons e (.cons_cons f (.slnil))))))).trans sub) (Or.inl ⟨no, yes⟩)
        | true =>
          have forbid := r.noPositiveFive [a,c,d,e,f] ((show [a,c,d,e,f].Sublist [a,b,c,d,e,f] from .cons_cons a (.cons b (.cons_cons c (.cons_cons d (.cons_cons e (.cons_cons f (.slnil))))))).trans sub) rfl
          have yes : chain (positive p) true [a,c,d,e,f] = true := by
            simp [chain, macd, mcde, mdef, hc, hd, he]
          exact Bool.false_ne_true (forbid.symm.trans yes)
  | true =>
    cases hc : positive p a c f with
    | false =>
      cases hd : positive p a d f with
      | false =>
        cases he : positive p a e f with
        | false =>
          have no : reaches p false 3 a f = true := by
            apply reachesOf (mid := [c,d,e]) ((show [c,d,e].Sublist [a,b,c,d,e,f] from .cons a (.cons b (.cons_cons c (.cons_cons d (.cons_cons e (.cons f (.slnil))))))).trans sub)
            · intro x hx
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
              rcases hx with rfl | rfl | rfl
              · simp [ltac, ltcf]
              · simp [ltad, ltdf]
              · simp [ltae, ltef]
            · change chain (positive p) false [a,c,d,e,f] = true
              simp [chain, macd, mcde, mdef, hc, hd, he]
          have yes : reaches p true 1 a f = true := by
            apply reachesOf (mid := [b]) ((show [b].Sublist [a,b,c,d,e,f] from .cons a (.cons_cons b (.cons c (.cons d (.cons e (.cons f (.slnil))))))).trans sub)
            · intro x hx
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
              rcases hx with rfl
              simp [ltab, ltbf]
            · change chain (positive p) true [a,b,f] = true
              simp [chain, hb]
          exact r.noJoined a f ((show [a,f].Sublist [a,b,c,d,e,f] from .cons_cons a (.cons b (.cons c (.cons d (.cons e (.cons_cons f (.slnil))))))).trans sub) (Or.inr ⟨no, yes⟩)
        | true =>
          have no : reaches p false 2 a f = true := by
            apply reachesOf (mid := [c,d]) ((show [c,d].Sublist [a,b,c,d,e,f] from .cons a (.cons b (.cons_cons c (.cons_cons d (.cons e (.cons f (.slnil))))))).trans sub)
            · intro x hx
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
              rcases hx with rfl | rfl
              · simp [ltac, ltcf]
              · simp [ltad, ltdf]
            · change chain (positive p) false [a,c,d,f] = true
              simp [chain, macd, mcdf, hc, hd]
          have yes : reaches p true 2 a f = true := by
            apply reachesOf (mid := [b,e]) ((show [b,e].Sublist [a,b,c,d,e,f] from .cons a (.cons_cons b (.cons c (.cons d (.cons_cons e (.cons f (.slnil))))))).trans sub)
            · intro x hx
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
              rcases hx with rfl | rfl
              · simp [ltab, ltbf]
              · simp [ltae, ltef]
            · change chain (positive p) true [a,b,e,f] = true
              simp [chain, mabe, mbef, hb, he]
          exact r.noJoined a f ((show [a,f].Sublist [a,b,c,d,e,f] from .cons_cons a (.cons b (.cons c (.cons d (.cons e (.cons_cons f (.slnil))))))).trans sub) (Or.inl ⟨no, yes⟩)
      | true =>
        cases he : positive p a e f with
        | false =>
          have no : reaches p false 2 a f = true := by
            apply reachesOf (mid := [c,e]) ((show [c,e].Sublist [a,b,c,d,e,f] from .cons a (.cons b (.cons_cons c (.cons d (.cons_cons e (.cons f (.slnil))))))).trans sub)
            · intro x hx
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
              rcases hx with rfl | rfl
              · simp [ltac, ltcf]
              · simp [ltae, ltef]
            · change chain (positive p) false [a,c,e,f] = true
              simp [chain, mace, mcef, hc, he]
          have yes : reaches p true 2 a f = true := by
            apply reachesOf (mid := [b,d]) ((show [b,d].Sublist [a,b,c,d,e,f] from .cons a (.cons_cons b (.cons c (.cons_cons d (.cons e (.cons f (.slnil))))))).trans sub)
            · intro x hx
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
              rcases hx with rfl | rfl
              · simp [ltab, ltbf]
              · simp [ltad, ltdf]
            · change chain (positive p) true [a,b,d,f] = true
              simp [chain, mabd, mbdf, hb, hd]
          exact r.noJoined a f ((show [a,f].Sublist [a,b,c,d,e,f] from .cons_cons a (.cons b (.cons c (.cons d (.cons e (.cons_cons f (.slnil))))))).trans sub) (Or.inl ⟨no, yes⟩)
        | true =>
          have forbid := r.noPositiveFive [a,b,d,e,f] ((show [a,b,d,e,f].Sublist [a,b,c,d,e,f] from .cons_cons a (.cons_cons b (.cons c (.cons_cons d (.cons_cons e (.cons_cons f (.slnil))))))).trans sub) rfl
          have yes : chain (positive p) true [a,b,d,e,f] = true := by
            simp [chain, mabd, mbde, mdef, hb, hd, he]
          exact Bool.false_ne_true (forbid.symm.trans yes)
    | true =>
      cases hd : positive p a d f with
      | false =>
        cases he : positive p a e f with
        | false =>
          have no : reaches p false 2 a f = true := by
            apply reachesOf (mid := [d,e]) ((show [d,e].Sublist [a,b,c,d,e,f] from .cons a (.cons b (.cons c (.cons_cons d (.cons_cons e (.cons f (.slnil))))))).trans sub)
            · intro x hx
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
              rcases hx with rfl | rfl
              · simp [ltad, ltdf]
              · simp [ltae, ltef]
            · change chain (positive p) false [a,d,e,f] = true
              simp [chain, made, mdef, hd, he]
          have yes : reaches p true 2 a f = true := by
            apply reachesOf (mid := [b,c]) ((show [b,c].Sublist [a,b,c,d,e,f] from .cons a (.cons_cons b (.cons_cons c (.cons d (.cons e (.cons f (.slnil))))))).trans sub)
            · intro x hx
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
              rcases hx with rfl | rfl
              · simp [ltab, ltbf]
              · simp [ltac, ltcf]
            · change chain (positive p) true [a,b,c,f] = true
              simp [chain, mabc, mbcf, hb, hc]
          exact r.noJoined a f ((show [a,f].Sublist [a,b,c,d,e,f] from .cons_cons a (.cons b (.cons c (.cons d (.cons e (.cons_cons f (.slnil))))))).trans sub) (Or.inl ⟨no, yes⟩)
        | true =>
          have forbid := r.noPositiveFive [a,b,c,e,f] ((show [a,b,c,e,f].Sublist [a,b,c,d,e,f] from .cons_cons a (.cons_cons b (.cons_cons c (.cons d (.cons_cons e (.cons_cons f (.slnil))))))).trans sub) rfl
          have yes : chain (positive p) true [a,b,c,e,f] = true := by
            simp [chain, mabc, mbce, mcef, hb, hc, he]
          exact Bool.false_ne_true (forbid.symm.trans yes)
      | true =>
        cases he : positive p a e f with
        | false =>
          have forbid := r.noPositiveFive [a,b,c,d,f] ((show [a,b,c,d,f].Sublist [a,b,c,d,e,f] from .cons_cons a (.cons_cons b (.cons_cons c (.cons_cons d (.cons e (.cons_cons f (.slnil))))))).trans sub) rfl
          have yes : chain (positive p) true [a,b,c,d,f] = true := by
            simp [chain, mabc, mbcd, mcdf, hb, hc, hd]
          exact Bool.false_ne_true (forbid.symm.trans yes)
        | true =>
          have forbid := r.noPositiveFive [a,b,c,d,f] ((show [a,b,c,d,f].Sublist [a,b,c,d,e,f] from .cons_cons a (.cons_cons b (.cons_cons c (.cons_cons d (.cons e (.cons_cons f (.slnil))))))).trans sub) rfl
          have yes : chain (positive p) true [a,b,c,d,f] = true := by
            simp [chain, mabc, mbcd, mcdf, hb, hc, hd]
          exact Bool.false_ne_true (forbid.symm.trans yes)

theorem noConvexSix_of_realizes {p : Points} (r : Realizes p) : NoConvexSix p := by
  intro xs sub length
  cases xs with
  | nil => simp at length
  | cons a xs =>
    cases xs with
    | nil => simp at length
    | cons b xs =>
      cases xs with
      | nil => simp at length
      | cons c xs =>
        cases xs with
        | nil => simp at length
        | cons d xs =>
          cases xs with
          | nil => simp at length
          | cons e xs =>
            cases xs with
            | nil => simp at length
            | cons f xs =>
              cases xs with
              | nil => exact sixInterior r a b c d e f sub
              | cons x xs => simp at length

#print axioms noConvexSix_of_realizes
end W140Convex
