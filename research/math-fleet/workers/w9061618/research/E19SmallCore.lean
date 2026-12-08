import Mathlib

/-! Structural reductions for the six- and seven-large-block cases of Erdős 19. -/
namespace E19SmallCore

variable {V : Type*} [Fintype V] [DecidableEq V]

abbrev FiveColorable (G : SimpleGraph V) :=
  ∃ c : V → Fin 5, ∀ x y, G.Adj x y → c x ≠ c y

private theorem color_from_image (G : SimpleGraph V) (f : V → V) (T : Finset V)
    (inside : ∀ x, f x ∈ T) (size : T.card ≤ 5)
    (proper : ∀ x y, G.Adj x y → f x ≠ f y) : FiveColorable G := by
  classical
  have bound : Fintype.card ↥T ≤ 5 := by simpa using size
  let label (x : T) : Fin 5 := Fin.castLE bound ((Fintype.equivFin ↥T) x)
  have faithful : Function.Injective label := by
    intro x y eq
    apply (Fintype.equivFin ↥T).injective
    exact Fin.ext (congrArg (fun k : Fin 5 => k.val) eq)
  refine ⟨fun x => label ⟨f x,inside x⟩,?_⟩
  intro x y edge eq
  exact proper x y edge (congrArg Subtype.val (faithful eq))

private theorem one_merge (G : SimpleGraph V) (a b : V)
    (size : Fintype.card V = 6) (ab : a ≠ b) (free : ¬ G.Adj a b) : FiveColorable G := by
  classical
  let f (x : V) := if x = a then b else x
  apply color_from_image G f (Finset.univ.erase a)
  · intro x
    apply Finset.mem_erase.mpr
    refine ⟨?_,Finset.mem_univ _⟩
    dsimp only [f]
    split_ifs <;> grind
  · simpa only [Finset.card_erase_of_mem (Finset.mem_univ a),Finset.card_univ,size] using
      (by decide : 6 - 1 ≤ (5 : ℕ))
  · intro x y edge eq
    have ne := edge.ne
    have reverse := G.adj_symm edge
    dsimp only [f] at eq
    split_ifs at eq <;> grind

/-- Collapse two different vertices onto retained color representatives. A common
representative is allowed exactly when the discarded vertices are nonadjacent. -/
private theorem two_merges (G : SimpleGraph V) (a b c d : V)
    (size : Fintype.card V = 7) (ac : a ≠ c)
    (ba : b ≠ a) (bc : b ≠ c) (da : d ≠ a) (dc : d ≠ c)
    (ab : ¬ G.Adj a b) (cd : ¬ G.Adj c d) (joint : b = d → ¬ G.Adj a c) :
    FiveColorable G := by
  classical
  let f (x : V) := if x = a then b else if x = c then d else x
  apply color_from_image G f ((Finset.univ.erase a).erase c)
  · intro x
    have fa : f x ≠ a := by
      dsimp only [f]
      split_ifs <;> assumption
    have fc : f x ≠ c := by
      dsimp only [f]
      split_ifs <;> assumption
    exact Finset.mem_erase.mpr ⟨fc,Finset.mem_erase.mpr ⟨fa,Finset.mem_univ _⟩⟩
  · have hc : c ∈ (Finset.univ : Finset V).erase a := by simp [ac.symm]
    simpa only [Finset.card_erase_of_mem hc,Finset.card_erase_of_mem (Finset.mem_univ a),
      Finset.card_univ,size] using (by decide : 7 - 1 - 1 ≤ (5 : ℕ))
  · intro x y edge eq
    have ne := edge.ne
    have reverse := G.adj_symm edge
    dsimp only [f] at eq
    split_ifs at eq <;> grind

theorem six_clique (G : SimpleGraph V) (size : Fintype.card V = 6)
    (hard : ¬ FiveColorable G) (a b : V) (ne : a ≠ b) : G.Adj a b := by
  classical
  by_contra h
  exact hard (one_merge G a b size ne h)

theorem seven_contains_six (G : SimpleGraph V) (size : Fintype.card V = 7)
    (hard : ¬ FiveColorable G) :
    ∃ omitted : V, ∀ x y, x ≠ omitted → y ≠ omitted → x ≠ y → G.Adj x y := by
  classical
  have nv : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  by_cases miss : ∃ a b : V, a ≠ b ∧ ¬ G.Adj a b
  · obtain ⟨a,b,ab,gap⟩ := miss
    have outside (x y : V) (xa : x ≠ a) (xb : x ≠ b) (ya : y ≠ a) (yb : y ≠ b)
        (xy : x ≠ y) : G.Adj x y := by
      by_contra no
      exact hard (two_merges G a b x y size xa.symm ab.symm xb.symm ya xy.symm
        gap no (fun same => (yb same.symm).elim))
    by_cases extra : ∃ c : V, c ≠ a ∧ c ≠ b ∧ ¬ G.Adj a c
    · obtain ⟨c,ca,cb,gapAC⟩ := extra
      have adjacentB (y : V) (ya : y ≠ a) (yb : y ≠ b) : G.Adj b y := by
        by_contra no
        by_cases yc : y = c
        · subst y
          exact hard (two_merges G a b c b size ca.symm ab.symm cb.symm ab.symm cb.symm
            gap (fun h => no (G.adj_symm h)) (fun _ => gapAC))
        · exact hard (two_merges G a c b y size ab ca cb ya yb gapAC no
            (fun same => (yc same.symm).elim))
      refine ⟨a,?_⟩
      intro x y xa ya xy
      by_cases xb : x = b
      · subst x
        exact adjacentB y ya xy.symm
      by_cases yb : y = b
      · subst y
        exact G.adj_symm (adjacentB x xa xy)
      exact outside x y xa xb ya yb xy
    · have adjacentA (y : V) (ya : y ≠ a) (yb : y ≠ b) : G.Adj a y := by
        by_contra no
        exact extra ⟨y,ya,yb,no⟩
      refine ⟨b,?_⟩
      intro x y xb yb xy
      by_cases xa : x = a
      · subst x
        exact adjacentA y xy.symm yb
      by_cases ya : y = a
      · subst y
        exact G.adj_symm (adjacentA x xy xb)
      exact outside x y xa xb ya yb xy
  · refine ⟨Classical.choice nv,?_⟩
    intro x y _ _ xy
    by_contra no
    exact miss ⟨x,y,xy,no⟩

/-- The conflict graph used by the registered Erdős 19 hypothesis. -/
def conflict (S : Finset (Finset (Fin 13))) : SimpleGraph ↥S where
  Adj A B := A ≠ B ∧ (A.val ∩ B.val).Nonempty
  symm := ⟨by
    intro A B h
    obtain ⟨v,hv⟩ := h.2
    obtain ⟨ha,hb⟩ := Finset.mem_inter.mp hv
    exact ⟨h.1.symm,v,Finset.mem_inter.mpr ⟨hb,ha⟩⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem six_meeting_blocks (S : Finset (Finset (Fin 13)))
    (size : S.card = 6 ∨ S.card = 7)
    (hard : ¬ ∃ c : S → Fin 5, ∀ A B, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B) :
    ∃ T ⊆ S, T.card = 6 ∧ ∀ a ∈ T, ∀ b ∈ T, a ≠ b → (a ∩ b).Nonempty := by
  classical
  have hG : ¬ FiveColorable (conflict S) := by
    rintro ⟨c,hc⟩
    exact hard ⟨c,fun A B ne meet => hc A B ⟨ne,meet⟩⟩
  rcases size with six | seven
  · refine ⟨S,(fun _ h => h),six,?_⟩
    intro a ha b hb ne
    exact (six_clique (conflict S) (by simpa using six) hG ⟨a,ha⟩ ⟨b,hb⟩
      (fun eq => ne (congrArg Subtype.val eq))).2
  · obtain ⟨omitted,clique⟩ := seven_contains_six (conflict S) (by simpa using seven) hG
    refine ⟨S.erase omitted.val,Finset.erase_subset _ _,?_,?_⟩
    · rw [Finset.card_erase_of_mem omitted.property,seven]
    · intro a ha b hb ne
      obtain ⟨na,haS⟩ := Finset.mem_erase.mp ha
      obtain ⟨nb,hbS⟩ := Finset.mem_erase.mp hb
      exact (clique ⟨a,haS⟩ ⟨b,hbS⟩ (fun eq => na (congrArg Subtype.val eq))
        (fun eq => nb (congrArg Subtype.val eq)) (fun eq => ne (congrArg Subtype.val eq))).2

end E19SmallCore
#print axioms E19SmallCore.six_clique
#print axioms E19SmallCore.seven_contains_six
#print axioms E19SmallCore.six_meeting_blocks
