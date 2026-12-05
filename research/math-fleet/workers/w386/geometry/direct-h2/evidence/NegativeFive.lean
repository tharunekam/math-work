import FiniteRules

namespace W386NegativeFive
open W40Coloring

structure Witness (g : Coloring) where
  point : Fin 5 → Point
  strict : ∀ {i j}, i < j → point i < point j
  negative : ∀ {i j k}, i < j → j < k → g (point i) (point j) (point k) = false

def slots (i : Fin 10) : Fin 5 × Fin 5 × Fin 5 :=
  [(0,1,2),(0,1,3),(0,1,4),(0,2,3),(0,2,4),(0,3,4),(1,2,3),(1,2,4),(1,3,4),(2,3,4)].getD i.val (0,0,0)

theorem slot_order : ∀ i, (slots i).1 < (slots i).2.1 ∧ (slots i).2.1 < (slots i).2.2 := by
  decide +kernel

theorem slot_injective : ∀ i j, slots i = slots j → i = j := by decide +kernel

theorem point_injective {g} (w : Witness g) (i j : Fin 5) (h : w.point i = w.point j) : i = j := by
  by_cases a : i < j
  · have e := w.strict a
    rw [h] at e
    exact False.elim (Nat.lt_irrefl _ e)
  by_cases b : j < i
  · have e := w.strict b
    rw [h] at e
    exact False.elim (Nat.lt_irrefl _ e)
  apply Fin.ext
  have ha : ¬ i.val < j.val := a
  have hb : ¬ j.val < i.val := b
  omega

def triple {g} (w : Witness g) (i : Fin 10) : Point × Point × Point :=
  let (a,b,c) := slots i
  (w.point a,w.point b,w.point c)

theorem ten_distinct_negative {g} (w : Witness g) :
    (∀ i j, triple w i = triple w j → i = j) ∧
    (∀ i, g (triple w i).1 (triple w i).2.1 (triple w i).2.2 = false) := by
  constructor
  · intro i j h
    apply slot_injective
    apply Prod.ext
    · exact point_injective w _ _ (congrArg Prod.fst h)
    · apply Prod.ext
      · exact point_injective w _ _ (congrArg (fun t => t.2.1) h)
      · exact point_injective w _ _ (congrArg (fun t => t.2.2) h)
  · intro i
    exact w.negative (slot_order i).1 (slot_order i).2

theorem endpoint {g} (w : Witness g) : End5 g (w.point 0) (w.point 4) false :=
  ⟨w.point 1,w.point 2,w.point 3,w.strict (by decide),w.strict (by decide),
   w.strict (by decide),w.strict (by decide),w.negative (by decide) (by decide),
   w.negative (by decide) (by decide),w.negative (by decide) (by decide)⟩

theorem endpoint_atom {g} (w : Witness g) :
    W40Rules.atomValue g (W40Rules.auxiliary 4 (w.point 0) (w.point 4)) = true := by
  classical
  change decide (End5 g (w.point 0) (w.point 4) false) = true
  exact decide_eq_true (endpoint w)

theorem endpoint_color {g} (w : Witness g) (ho : ¬ Outcome g) (q : Point)
    (lo : w.point 0 < q) (hi : q < w.point 4) : g (w.point 0) q (w.point 4) = false := by
  cases hs : g (w.point 0) q (w.point 4)
  · rfl
  · obtain ⟨a,b,c,ha,hb,hc,hd,h₁,h₂,h₃⟩ := endpoint w
    exact False.elim (ho (Or.inr (Or.inr (Or.inr ⟨_,_,q,a,b,c,lo,hi,ha,hb,hc,hd,hs,h₁,h₂,h₃⟩))))

theorem exclude_true_four {g} (w : Witness g) (ho : ¬ Outcome g)
    (i j k l : Fin 5) (ij : i < j) (jk : j < k) (kl : k < l) :
    ¬ End4 g (w.point i) (w.point l) true := by
  rintro ⟨a,b,ia,ab,bl,p,q⟩
  exact ho (Or.inr (Or.inr (Or.inl ⟨_,_,a,b,w.point j,w.point k,ia,ab,bl,
    w.strict ij,w.strict jk,w.strict kl,p,q,w.negative ij jk,w.negative jk kl⟩)))

def window (g : Coloring) (v : Fin 6 → Point) (i : Fin 4) : Bool :=
  g (v ⟨i.val,by omega⟩) (v ⟨i.val+1,by omega⟩) (v ⟨i.val+2,by omega⟩)

theorem some_positive {g} (ho : ¬ Outcome g) (v : Fin 6 → Point)
    (inc : ∀ {i j}, i < j → v i < v j) : ∃ i, window g v i = true := by
  by_cases q : ∃ i, window g v i = true
  · exact q
  have h (i : Fin 4) : window g v i = false := by
    cases e : window g v i
    · rfl
    · exact False.elim (q ⟨i,e⟩)
  exact False.elim (ho (Or.inr (Or.inl ⟨v 0,v 1,v 2,v 3,v 4,v 5,
    inc (by decide),inc (by decide),inc (by decide),inc (by decide),inc (by decide),h 0,h 1,h 2,h 3⟩)))

theorem inserted_positive {g} (ho : ¬ Outcome g) (v : Fin 6 → Point)
    (inc : ∀ {i j}, i < j → v i < v j) (hole : Fin 6)
    (others : ∀ i : Fin 4, hole.val < i.val ∨ i.val+2 < hole.val → window g v i = false) :
    ∃ i : Fin 4, i.val ≤ hole.val ∧ hole.val ≤ i.val+2 ∧ window g v i = true := by
  obtain ⟨i,e⟩ := some_positive ho v inc
  have hn : ¬ (hole.val < i.val ∨ i.val+2 < hole.val) := by
    intro hz
    rw [others i hz] at e
    contradiction
  exact ⟨i,by omega,by omega,e⟩

end W386NegativeFive

#print axioms W386NegativeFive.ten_distinct_negative
#print axioms W386NegativeFive.endpoint_atom
#print axioms W386NegativeFive.endpoint_color
#print axioms W386NegativeFive.exclude_true_four
#print axioms W386NegativeFive.inserted_positive

