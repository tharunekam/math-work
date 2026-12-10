import ClassifierPetersenSplit

/-!
# From split coordinates to permutations

Encode a point by a center or by a lifted edge, and encode a line by a
lifted transversal or by a center and its rank in sheet zero.  For each
mate system both encodings are injective, so a table of distinct codes
on the model indices gives genuine permutations of the 35 vertices.
-/

namespace Cage70.Petersen

open Finset Erdos64Cage35 Cage70.PartialHall Cage70.PetersenMates

abbrev PointCode := Color ⊕ (Color × Rank3 × Sheet)
abbrev LineCode := (Fin 10 × Sheet) ⊕ (Color × Rank3)
abbrev StarMap := Color → Rank3 → Vertex35
abbrev RankMap := Color → Rank3 → Rank3

def pairCode : Fin 10 → Finset Color :=
  ![{0,1}, {0,2}, {0,3}, {0,4}, {1,2}, {1,3}, {1,4}, {2,3}, {2,4}, {3,4}]

theorem pairCode_card : ∀ k, (pairCode k).card = 2 := by decide +kernel

theorem pairCode_inj : ∀ k m, pairCode k = pairCode m → k = m := by decide +kernel

def decodePoint (c : Chart) (p : LiftMap) : PointCode → Vertex35
  | .inl a => c a
  | .inr (a, r, i) => p a r i

def decodeLine (c : Chart) (l : SectionMap) (z : StarMap) : LineCode → Vertex35
  | .inl (k, i) => l ((pairCode k).map c) i
  | .inr (a, r) => z a r

def Stars (R : Matrix35) (c : Chart) (p : LiftMap) (f : RankMap) (z : StarMap) : Prop :=
  ∀ a r, R (c a) (z a r) = true ∧ R (p a r 0) (z a r) = true ∧
    R (p a (f a r) 1) (z a r) = true

variable {R : Matrix35} {S : GroupLabel} {l : SectionMap} {v : VoltageMap}
    {c : Chart} {p : LiftMap} {f : RankMap} {z : StarMap}

theorem decodePoint_inj (h : ValidInc 35 R) (hs : Five R S)
    (hc : univ.map c = S) (hl : Sections R S l) (hp : Coordinates R c l v p) :
    Function.Injective (decodePoint c p) := by
  have diff (a b : Color) (r : Rank3) (i : Sheet) : c a ≠ p b r i := by
    intro eq
    exact group_not_center hs (chart_mem hc b) (coordinate_group h hs hc hl hp b r i)
      (eq ▸ chart_mem hc a)
  rintro (a | ⟨a, r, i⟩) (b | ⟨b, s, j⟩) eq
  · exact congrArg Sum.inl (c.injective eq)
  · exact (diff _ _ _ _ eq).elim
  · exact (diff _ _ _ _ eq.symm).elim
  · have ab : a = b := by
      by_contra ne
      exact distinct_colors h hs hc hl hp ne r s i j eq
    subst b
    have e : (r, i) = (s, j) := coordinate_injective h hs hc hl hp a
      (a₁ := (r, i)) (a₂ := (s, j)) eq
    cases e
    rfl

theorem choose_stars (h : ValidInc 35 R) (hs : Five R S)
    (hc : univ.map c = S) (hl : Sections R S l) (hp : Coordinates R c l v p)
    (hf : Mated R p f) : ∃ z, Stars R c p f z := by
  have ex (a : Color) (r : Rank3) : ∃ w, R (c a) w = true ∧
      R (p a r 0) w = true ∧ R (p a (f a r) 1) w = true := by
    obtain ⟨hx, u, hcu, hxu⟩ := (mem_filter.mp (coordinate_group h hs hc hl hp a r 0)).2
    obtain ⟨hy, t, hct, hyt⟩ := (mem_filter.mp (coordinate_group h hs hc hl hp a (f a r) 1)).2
    obtain ⟨ne, w, hxw, hyw⟩ := hf a r
    have eq : w = t := by
      by_contra neq
      exact h.no_6cycle ne hx.symm hy.symm neq hxw hyw hyt hct hcu hxu
    exact ⟨w, eq.symm ▸ hct, hxw, hyw⟩
  choose z hz using ex
  exact ⟨z, hz⟩

theorem star_inj (h : ValidInc 35 R) (hs : Five R S)
    (hc : univ.map c = S) (hl : Sections R S l) (hp : Coordinates R c l v p)
    (hv : SplitAt c v) (hz : Stars R c p f z)
    {a b : Color} {r s : Rank3} (he : z a r = z b s) : (a, r) = (b, s) := by
  have ab : a = b := by
    by_contra ne
    have e1 : z a r ∈ pencil R (c a) := mem_filter.mpr ⟨mem_univ _, (hz a r).1⟩
    have e2 : z b s ∈ pencil R (c b) := mem_filter.mpr ⟨mem_univ _, (hz b s).1⟩
    rw [he] at e1
    exact Finset.disjoint_left.mp (center_pencils_disjoint hs (chart_mem hc a)
      (chart_mem hc b) (c.injective.ne ne)) e1 e2
  subst b
  have rs : r = s := by
    by_contra ne
    have neq : p a r 0 ≠ p a s 0 := by
      intro eq
      have pair : (r, (0 : Sheet)) = (s, (0 : Sheet)) :=
        coordinate_injective h hs hc hl hp a (a₁ := (r, 0)) (a₂ := (s, 0)) eq
      exact ne (congrArg Prod.fst pair)
    apply same_sheet_forbidden h hs hc hl hp hv a r s 0
    exact ⟨neq, z a r, (hz a r).2.1, by rw [he]; exact (hz a s).2.1⟩
  rw [rs]

theorem decodeLine_inj (h : ValidInc 35 R) (hs : Five R S)
    (hc : univ.map c = S) (hl : Sections R S l) (hp : Coordinates R c l v p)
    (hv : SplitAt c v) (hz : Stars R c p f z) :
    Function.Injective (decodeLine c l z) := by
  have ok (k : Fin 10) : IsLabel S ((pairCode k).map c) :=
    ⟨chart_sub hc _, by rw [card_map, pairCode_card]⟩
  have diff (k : Fin 10) (i : Sheet) (a : Color) (r : Rank3) :
      l ((pairCode k).map c) i ≠ z a r := by
    intro eq
    exact transversal_not_center (chart_mem hc a) (section_transversal hl (ok k) i)
      (by rw [eq]; exact (hz a r).1)
  rintro (⟨k, i⟩ | ⟨a, r⟩) (⟨m, j⟩ | ⟨b, s⟩) eq
  · change l ((pairCode k).map c) i = l ((pairCode m).map c) j at eq
    have lab := section_label hl (ok k) i
    rw [eq, section_label hl (ok m) j] at lab
    have km := pairCode_inj m k (chart_inj lab)
    subst m
    have ij := (hl _ (ok k)).1 eq
    rw [ij]
  · exact (diff _ _ _ _ eq).elim
  · exact (diff _ _ _ _ eq.symm).elim
  · exact congrArg Sum.inr (star_inj (a := a) (b := b) (r := r) (s := s) h hs hc hl hp hv hz eq)

def codeInc (f : RankMap) : PointCode → LineCode → Bool
  | .inl _, .inl _ => false
  | .inl a, .inr (b, _) => decide (a = b)
  | .inr (a, r, i), .inl (k, j) =>
    decide (i = j ∧ (pairCode k = firstPair a r ∨ pairCode k = secondPair a r))
  | .inr (a, r, i), .inr (b, s) =>
    decide (a = b ∧ ((r = s ∧ i = 0) ∨ (r = f b s ∧ i = 1)))

theorem code_sound (hp : Coordinates R c l v p) (hv : SplitAt c v)
    (hz : Stars R c p f z) (x : PointCode) (y : LineCode)
    (he : codeInc f x y = true) : R (decodePoint c p x) (decodeLine c l z y) = true := by
  rcases x with a | ⟨a, r, i⟩ <;> rcases y with ⟨k, j⟩ | ⟨b, s⟩
  · exact Bool.false_ne_true he |>.elim
  · have eq : a = b := of_decide_eq_true he
    subst b
    exact (hz a s).1
  · have eq : i = j ∧ (pairCode k = firstPair a r ∨ pairCode k = secondPair a r) :=
      of_decide_eq_true he
    change R (p a r i) (l ((pairCode k).map c) j) = true
    rcases eq with ⟨rfl, e | e⟩
    · rw [e]
      exact (split_incidents hp hv a r i).1
    · rw [e]
      exact (split_incidents hp hv a r i).2
  · have eq : a = b ∧ ((r = s ∧ i = 0) ∨ (r = f b s ∧ i = 1)) := of_decide_eq_true he
    rcases eq with ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact (hz a r).2.1
    · exact (hz a s).2.2

end Cage70.Petersen

#print axioms Cage70.Petersen.decodePoint_inj
#print axioms Cage70.Petersen.choose_stars
#print axioms Cage70.Petersen.decodeLine_inj
#print axioms Cage70.Petersen.code_sound
