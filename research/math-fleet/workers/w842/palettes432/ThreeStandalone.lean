import OMAReductions.R_opg_exact_colorings_of_graphs_R2_H1_R1

namespace Erickson.Homogeneous

open Finset

/-- A class can give no new color, one shared color, or one color per token. -/
inductive Mode where
  | off | shared | unique
deriving DecidableEq

def Mode.count : Mode → Nat → Nat
  | .off, _ => 0
  | .shared, n => if 0 < n then 1 else 0
  | .unique, n => n

def Mode.paint {A : Type*} : Mode → A → Option (Option A)
  | .off, _ => none
  | .shared, _ => some none
  | .unique, a => some (some a)

def Mode.support {A : Type*} [DecidableEq A] (m : Mode) (s : Finset A) :
    Finset (Option A) :=
  match m with
  | .off => ∅
  | .shared => if s.Nonempty then {none} else ∅
  | .unique => s.image some

theorem Mode.mem_support {A : Type*} [DecidableEq A] (m : Mode) (s : Finset A) (q : Option A) :
    q ∈ m.support s ↔ ∃ x ∈ s, m.paint x = some q := by
  cases m with
  | off => simp [Mode.support, Mode.paint]
  | unique => simp [Mode.support, Mode.paint, Finset.mem_image]
  | shared =>
    by_cases hs : s.Nonempty
    · obtain ⟨w, hw⟩ := hs
      simp only [Mode.support, Mode.paint, if_pos (show s.Nonempty from ⟨w, hw⟩), Finset.mem_singleton,
        Option.some.injEq]
      constructor
      · rintro rfl
        exact ⟨w, hw, rfl⟩
      · rintro ⟨_, _, h⟩
        exact h.symm
    · have hz : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
      subst s
      simp [Mode.support, Mode.paint]

theorem Mode.card_support {A : Type*} [DecidableEq A] (m : Mode) (s : Finset A) :
    (m.support s).card = m.count s.card := by
  cases m with
  | off => simp [Mode.support, Mode.count]
  | unique =>
    change (s.image some).card = s.card
    exact Finset.card_image_of_injective _ (fun _ _ e => Option.some.inj e)
  | shared =>
    by_cases hs : s.Nonempty
    · simp [Mode.support, Mode.count, hs, Finset.card_pos.mpr hs]
    · have hz : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
      subst s
      simp [Mode.support, Mode.count]

theorem pair_tokens {A : Type*} [DecidableEq A] {S w : Finset A} :
    w ∈ S.powersetCard 2 ↔ ∃ i ∈ S, ∃ j ∈ S, i ≠ j ∧ ({i,j} : Finset A) = w := by
  rw [Finset.mem_powersetCard]
  constructor
  · rintro ⟨hs,hc⟩
    obtain ⟨i,j,hij,rfl⟩ := Finset.card_eq_two.mp hc
    exact ⟨i,hs (by simp),j,hs (by simp),hij,rfl⟩
  · rintro ⟨i,hi,j,hj,hij,rfl⟩
    refine ⟨?_, Finset.card_pair hij⟩
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hi
    · exact hj

def realized {V C : Type*} [DecidableEq V] [DecidableEq C]
    (edgeFn : V → V → C) (base : C) (U : Finset V) :=
  insert base (((U ×ˢ U).filter fun z => z.1 ≠ z.2).image (fun z => edgeFn z.1 z.2))

theorem mem_realized {V C : Type*} [DecidableEq V] [DecidableEq C]
    (edgeFn : V → V → C) (base q : C) (U : Finset V) :
    q ∈ realized edgeFn base U ↔ q=base ∨ ∃ u ∈ U, ∃ v ∈ U, u≠v ∧ edgeFn u v=q := by
  simp only [realized,mem_insert,mem_image,mem_filter,mem_product,Prod.exists]
  aesop

end Erickson.Homogeneous

namespace Erickson.Homogeneous.Three

open Finset

structure Modes3 where
  edgeA : Mode
  tailA : Mode
  edgeB : Mode
  tailB : Mode
  edgeC : Mode
  tailC : Mode
  crossAB : Mode
  crossAC : Mode
  crossBC : Mode

abbrev V3 (A B C : Type*) := Option (A ⊕ (B ⊕ C))

abbrev Raw3 (A B C : Type*) :=
  (Finset A) ⊕ ((A) ⊕ ((Finset B) ⊕ ((B) ⊕ ((Finset C) ⊕ ((C) ⊕ ((A × B) ⊕ ((A × C) ⊕ ((B × C)))))))))

abbrev Painted3 (A B C : Type*) :=
  (Option (Finset A)) ⊕ ((Option (A)) ⊕ ((Option (Finset B)) ⊕ ((Option (B)) ⊕ ((Option (Finset C)) ⊕ ((Option (C)) ⊕ ((Option (A × B)) ⊕ ((Option (A × C)) ⊕ ((Option (B × C))))))))))

def raw3 {A B C : Type*} [DecidableEq A] [DecidableEq B] [DecidableEq C] (S : Finset A) (T : Finset B) (R : Finset C) : Finset (Raw3 A B C) :=
  (S.powersetCard 2).disjSum ((S).disjSum ((T.powersetCard 2).disjSum ((T).disjSum ((R.powersetCard 2).disjSum ((R).disjSum ((S ×ˢ T).disjSum ((S ×ˢ R).disjSum ((T ×ˢ R)))))))))

def palette3 {A B C : Type*} [DecidableEq A] [DecidableEq B] [DecidableEq C] (g : Modes3) (S : Finset A) (T : Finset B) (R : Finset C) : Finset (Option (Painted3 A B C)) :=
  ((g.edgeA.support (S.powersetCard 2)).disjSum ((g.tailA.support (S)).disjSum ((g.edgeB.support (T.powersetCard 2)).disjSum ((g.tailB.support (T)).disjSum ((g.edgeC.support (R.powersetCard 2)).disjSum ((g.tailC.support (R)).disjSum ((g.crossAB.support (S ×ˢ T)).disjSum ((g.crossAC.support (S ×ˢ R)).disjSum ((g.crossBC.support (T ×ˢ R))))))))))).insertNone

def Modes3.mass (g : Modes3) (a b d : Nat) :=
  (g.edgeA.count (a.choose 2) + (g.tailA.count (a) + (g.edgeB.count (b.choose 2) + (g.tailB.count (b) + (g.edgeC.count (d.choose 2) + (g.tailC.count (d) + (g.crossAB.count (a*b) + (g.crossAC.count (a*d) + (g.crossBC.count (b*d)))))))))) + 1

theorem palette3_card {A B C : Type*} [DecidableEq A] [DecidableEq B] [DecidableEq C] (g : Modes3) (S : Finset A) (T : Finset B) (R : Finset C) :
    (palette3 g S T R).card = g.mass S.card T.card R.card := by
  simp only [palette3,Modes3.mass,Finset.card_insertNone,Finset.card_disjSum,Mode.card_support,Finset.card_powersetCard,Finset.card_product]

def left3 {A B C : Type*} [Fintype A] [DecidableEq A] [DecidableEq B] [DecidableEq C] (U : Finset (V3 A B C)) : Finset A :=
  univ.filter fun i => some (.inl (i)) ∈ U

def middle3 {A B C : Type*} [Fintype B] [DecidableEq A] [DecidableEq B] [DecidableEq C] (U : Finset (V3 A B C)) : Finset B :=
  univ.filter fun i => some (.inr (.inl (i))) ∈ U

def right3 {A B C : Type*} [Fintype C] [DecidableEq A] [DecidableEq B] [DecidableEq C] (U : Finset (V3 A B C)) : Finset C :=
  univ.filter fun i => some (.inr (.inr (i))) ∈ U

def pattern3 {A B C : Type*} [DecidableEq A] [DecidableEq B] [DecidableEq C]  : V3 A B C → V3 A B C → Option (Raw3 A B C)
  | none,none => none
  | some (.inl (i)),some (.inl (j)) => some (.inl ({i,j}))
  | none,some (.inl (i)) | some (.inl (i)),none => some (.inr (.inl (i)))
  | some (.inr (.inl (i))),some (.inr (.inl (j))) => some (.inr (.inr (.inl ({i,j}))))
  | none,some (.inr (.inl (i))) | some (.inr (.inl (i))),none => some (.inr (.inr (.inr (.inl (i)))))
  | some (.inr (.inr (i))),some (.inr (.inr (j))) => some (.inr (.inr (.inr (.inr (.inl ({i,j}))))))
  | none,some (.inr (.inr (i))) | some (.inr (.inr (i))),none => some (.inr (.inr (.inr (.inr (.inr (.inl (i)))))))
  | some (.inl (i)),some (.inr (.inl (j))) | some (.inr (.inl (j))),some (.inl (i)) => some (.inr (.inr (.inr (.inr (.inr (.inr (.inl ((i,j)))))))))
  | some (.inl (i)),some (.inr (.inr (j))) | some (.inr (.inr (j))),some (.inl (i)) => some (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ((i,j))))))))))
  | some (.inr (.inl (i))),some (.inr (.inr (j))) | some (.inr (.inr (j))),some (.inr (.inl (i))) => some (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ((i,j))))))))))

theorem pattern3_symm {A B C : Type*} [DecidableEq A] [DecidableEq B] [DecidableEq C] (u v : V3 A B C) : pattern3 u v = pattern3 v u := by
  rcases u with _ | (i | (j | k)) <;> rcases v with _ | (a | (b | d)) <;> simp [pattern3,Finset.pair_comm]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem raw3_realized {A B C : Type*} [Fintype A] [Fintype B] [Fintype C] [DecidableEq A] [DecidableEq B] [DecidableEq C] (U : Finset (V3 A B C)) (hu : none ∈ U) (w : Raw3 A B C) :
    w ∈ raw3 (left3 U) (middle3 U) (right3 U) ↔ ∃ x ∈ U, ∃ y ∈ U, x ≠ y ∧ pattern3 x y = some w := by
  constructor
  · intro h
    rcases w with q | (i | (q | (i | (q | (i | (⟨i,j⟩ | (⟨i,j⟩ | (⟨i,j⟩))))))))
    · have hq : q ∈ (left3 U).powersetCard 2 := by simpa [raw3] using h
      obtain ⟨i,hi,j,hj,ne,e⟩ := pair_tokens.mp hq
      exact ⟨some (.inl (i)),by simpa [left3] using hi,some (.inl (j)),by simpa [left3] using hj,
        by simpa using ne,congrArg (fun z => some (Sum.inl (z))) e⟩
    · exact ⟨none,hu,some (.inl (i)),by simpa [raw3,left3] using h,by simp,rfl⟩
    · have hq : q ∈ (middle3 U).powersetCard 2 := by simpa [raw3] using h
      obtain ⟨i,hi,j,hj,ne,e⟩ := pair_tokens.mp hq
      exact ⟨some (.inr (.inl (i))),by simpa [middle3] using hi,some (.inr (.inl (j))),by simpa [middle3] using hj,
        by simpa using ne,congrArg (fun z => some (Sum.inr (Sum.inr (Sum.inl (z))))) e⟩
    · exact ⟨none,hu,some (.inr (.inl (i))),by simpa [raw3,middle3] using h,by simp,rfl⟩
    · have hq : q ∈ (right3 U).powersetCard 2 := by simpa [raw3] using h
      obtain ⟨i,hi,j,hj,ne,e⟩ := pair_tokens.mp hq
      exact ⟨some (.inr (.inr (i))),by simpa [right3] using hi,some (.inr (.inr (j))),by simpa [right3] using hj,
        by simpa using ne,congrArg (fun z => some (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (z))))))) e⟩
    · exact ⟨none,hu,some (.inr (.inr (i))),by simpa [raw3,right3] using h,by simp,rfl⟩
    · have mem : some (.inl (i)) ∈ U ∧ some (.inr (.inl (j))) ∈ U := by
        simpa [raw3,left3,middle3] using h
      exact ⟨_,mem.1,_,mem.2,by simp,rfl⟩
    · have mem : some (.inl (i)) ∈ U ∧ some (.inr (.inr (j))) ∈ U := by
        simpa [raw3,left3,right3] using h
      exact ⟨_,mem.1,_,mem.2,by simp,rfl⟩
    · have mem : some (.inr (.inl (i))) ∈ U ∧ some (.inr (.inr (j))) ∈ U := by
        simpa [raw3,middle3,right3] using h
      exact ⟨_,mem.1,_,mem.2,by simp,rfl⟩
  · rintro ⟨x,hx,y,hy,hn,he⟩
    rcases x with _ | (i | (j | k)) <;> rcases y with _ | (a | (b | d))
    · exact (hn rfl).elim
    · simp only [pattern3,Option.some.injEq] at he
      subst w
      simpa [raw3,left3] using hy
    · simp only [pattern3,Option.some.injEq] at he
      subst w
      simpa [raw3,middle3] using hy
    · simp only [pattern3,Option.some.injEq] at he
      subst w
      simpa [raw3,right3] using hy
    · simp only [pattern3,Option.some.injEq] at he
      subst w
      simpa [raw3,left3] using hx
    · simp only [pattern3,Option.some.injEq] at he
      subst w
      simp only [raw3,inl_mem_disjSum,pair_tokens]
      exact ⟨_,by simpa [left3] using hx,_,by simpa [left3] using hy,by simpa using hn,rfl⟩
    · simp only [pattern3,Option.some.injEq] at he
      subst w
      simp [raw3,left3,middle3,hx,hy]
    · simp only [pattern3,Option.some.injEq] at he
      subst w
      simp [raw3,left3,right3,hx,hy]
    · simp only [pattern3,Option.some.injEq] at he
      subst w
      simpa [raw3,middle3] using hx
    · simp only [pattern3,Option.some.injEq] at he
      subst w
      simp [raw3,middle3,left3,hx,hy]
    · simp only [pattern3,Option.some.injEq] at he
      subst w
      simp only [raw3,inr_mem_disjSum,inl_mem_disjSum,pair_tokens]
      exact ⟨_,by simpa [middle3] using hx,_,by simpa [middle3] using hy,by simpa using hn,rfl⟩
    · simp only [pattern3,Option.some.injEq] at he
      subst w
      simp [raw3,middle3,right3,hx,hy]
    · simp only [pattern3,Option.some.injEq] at he
      subst w
      simpa [raw3,right3] using hx
    · simp only [pattern3,Option.some.injEq] at he
      subst w
      simp [raw3,right3,left3,hx,hy]
    · simp only [pattern3,Option.some.injEq] at he
      subst w
      simp [raw3,right3,middle3,hx,hy]
    · simp only [pattern3,Option.some.injEq] at he
      subst w
      simp only [raw3,inr_mem_disjSum,inl_mem_disjSum,pair_tokens]
      exact ⟨_,by simpa [right3] using hx,_,by simpa [right3] using hy,by simpa using hn,rfl⟩

def render3 {A B C : Type*} (g : Modes3) : Raw3 A B C → Option (Painted3 A B C)
  | .inl (x) => (g.edgeA.paint x).map (fun z => .inl (z))
  | .inr (.inl (x)) => (g.tailA.paint x).map (fun z => .inr (.inl (z)))
  | .inr (.inr (.inl (x))) => (g.edgeB.paint x).map (fun z => .inr (.inr (.inl (z))))
  | .inr (.inr (.inr (.inl (x)))) => (g.tailB.paint x).map (fun z => .inr (.inr (.inr (.inl (z)))))
  | .inr (.inr (.inr (.inr (.inl (x))))) => (g.edgeC.paint x).map (fun z => .inr (.inr (.inr (.inr (.inl (z))))))
  | .inr (.inr (.inr (.inr (.inr (.inl (x)))))) => (g.tailC.paint x).map (fun z => .inr (.inr (.inr (.inr (.inr (.inl (z)))))))
  | .inr (.inr (.inr (.inr (.inr (.inr (.inl (x))))))) => (g.crossAB.paint x).map (fun z => .inr (.inr (.inr (.inr (.inr (.inr (.inl (z))))))))
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (x)))))))) => (g.crossAC.paint x).map (fun z => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (z)))))))))
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (x)))))))) => (g.crossBC.paint x).map (fun z => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (z)))))))))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem rendered3_mem {A B C : Type*} [DecidableEq A] [DecidableEq B] [DecidableEq C] (g : Modes3) (S : Finset A) (T : Finset B) (R : Finset C) (q : Painted3 A B C) :
    some q ∈ palette3 g S T R ↔ ∃ w ∈ raw3 S T R, render3 g w = some q := by
  constructor
  · intro h
    rcases q with z | (z | (z | (z | (z | (z | (z | (z | (z))))))))
    · simp only [palette3,some_mem_insertNone,inl_mem_disjSum,Mode.mem_support] at h
      obtain ⟨x,hx,he⟩ := h
      exact ⟨.inl (x),by simpa [raw3] using hx,by simp [render3,he]⟩
    · simp only [palette3,some_mem_insertNone,inr_mem_disjSum,inl_mem_disjSum,Mode.mem_support] at h
      obtain ⟨x,hx,he⟩ := h
      exact ⟨.inr (.inl (x)),by simpa [raw3] using hx,by simp [render3,he]⟩
    · simp only [palette3,some_mem_insertNone,inr_mem_disjSum,inl_mem_disjSum,Mode.mem_support] at h
      obtain ⟨x,hx,he⟩ := h
      exact ⟨.inr (.inr (.inl (x))),by simpa [raw3] using hx,by simp [render3,he]⟩
    · simp only [palette3,some_mem_insertNone,inr_mem_disjSum,inl_mem_disjSum,Mode.mem_support] at h
      obtain ⟨x,hx,he⟩ := h
      exact ⟨.inr (.inr (.inr (.inl (x)))),by simpa [raw3] using hx,by simp [render3,he]⟩
    · simp only [palette3,some_mem_insertNone,inr_mem_disjSum,inl_mem_disjSum,Mode.mem_support] at h
      obtain ⟨x,hx,he⟩ := h
      exact ⟨.inr (.inr (.inr (.inr (.inl (x))))),by simpa [raw3] using hx,by simp [render3,he]⟩
    · simp only [palette3,some_mem_insertNone,inr_mem_disjSum,inl_mem_disjSum,Mode.mem_support] at h
      obtain ⟨x,hx,he⟩ := h
      exact ⟨.inr (.inr (.inr (.inr (.inr (.inl (x)))))),by simpa [raw3] using hx,by simp [render3,he]⟩
    · simp only [palette3,some_mem_insertNone,inr_mem_disjSum,inl_mem_disjSum,Mode.mem_support] at h
      obtain ⟨x,hx,he⟩ := h
      exact ⟨.inr (.inr (.inr (.inr (.inr (.inr (.inl (x))))))),by simpa [raw3] using hx,by simp [render3,he]⟩
    · simp only [palette3,some_mem_insertNone,inr_mem_disjSum,inl_mem_disjSum,Mode.mem_support] at h
      obtain ⟨x,hx,he⟩ := h
      exact ⟨.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (x)))))))),by simpa [raw3] using hx,by simp [render3,he]⟩
    · simp only [palette3,some_mem_insertNone,inr_mem_disjSum,Mode.mem_support] at h
      obtain ⟨x,hx,he⟩ := h
      exact ⟨.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (x)))))))),by simpa [raw3] using hx,by simp [render3,he]⟩
  · rintro ⟨w,hw,he⟩
    rcases w with x | (x | (x | (x | (x | (x | (x | (x | (x))))))))
    · cases hx : g.edgeA.paint x with
      | none => simp [render3,hx] at he
      | some z =>
        simp only [render3,hx,Option.map_some,Option.some.injEq] at he
        subst q
        simp only [palette3,some_mem_insertNone,inl_mem_disjSum,Mode.mem_support]
        exact ⟨x,by simpa [raw3] using hw,hx⟩
    · cases hx : g.tailA.paint x with
      | none => simp [render3,hx] at he
      | some z =>
        simp only [render3,hx,Option.map_some,Option.some.injEq] at he
        subst q
        simp only [palette3,some_mem_insertNone,inr_mem_disjSum,inl_mem_disjSum,Mode.mem_support]
        exact ⟨x,by simpa [raw3] using hw,hx⟩
    · cases hx : g.edgeB.paint x with
      | none => simp [render3,hx] at he
      | some z =>
        simp only [render3,hx,Option.map_some,Option.some.injEq] at he
        subst q
        simp only [palette3,some_mem_insertNone,inr_mem_disjSum,inl_mem_disjSum,Mode.mem_support]
        exact ⟨x,by simpa [raw3] using hw,hx⟩
    · cases hx : g.tailB.paint x with
      | none => simp [render3,hx] at he
      | some z =>
        simp only [render3,hx,Option.map_some,Option.some.injEq] at he
        subst q
        simp only [palette3,some_mem_insertNone,inr_mem_disjSum,inl_mem_disjSum,Mode.mem_support]
        exact ⟨x,by simpa [raw3] using hw,hx⟩
    · cases hx : g.edgeC.paint x with
      | none => simp [render3,hx] at he
      | some z =>
        simp only [render3,hx,Option.map_some,Option.some.injEq] at he
        subst q
        simp only [palette3,some_mem_insertNone,inr_mem_disjSum,inl_mem_disjSum,Mode.mem_support]
        exact ⟨x,by simpa [raw3] using hw,hx⟩
    · cases hx : g.tailC.paint x with
      | none => simp [render3,hx] at he
      | some z =>
        simp only [render3,hx,Option.map_some,Option.some.injEq] at he
        subst q
        simp only [palette3,some_mem_insertNone,inr_mem_disjSum,inl_mem_disjSum,Mode.mem_support]
        exact ⟨x,by simpa [raw3] using hw,hx⟩
    · cases hx : g.crossAB.paint x with
      | none => simp [render3,hx] at he
      | some z =>
        simp only [render3,hx,Option.map_some,Option.some.injEq] at he
        subst q
        simp only [palette3,some_mem_insertNone,inr_mem_disjSum,inl_mem_disjSum,Mode.mem_support]
        exact ⟨x,by simpa [raw3] using hw,hx⟩
    · cases hx : g.crossAC.paint x with
      | none => simp [render3,hx] at he
      | some z =>
        simp only [render3,hx,Option.map_some,Option.some.injEq] at he
        subst q
        simp only [palette3,some_mem_insertNone,inr_mem_disjSum,inl_mem_disjSum,Mode.mem_support]
        exact ⟨x,by simpa [raw3] using hw,hx⟩
    · cases hx : g.crossBC.paint x with
      | none => simp [render3,hx] at he
      | some z =>
        simp only [render3,hx,Option.map_some,Option.some.injEq] at he
        subst q
        simp only [palette3,some_mem_insertNone,inr_mem_disjSum,Mode.mem_support]
        exact ⟨x,by simpa [raw3] using hw,hx⟩

def edge3 {A B C : Type*} [DecidableEq A] [DecidableEq B] [DecidableEq C] (g : Modes3) (u v : V3 A B C) : Option (Painted3 A B C) :=
  if u=v then none else (pattern3 u v).bind (render3 g)

theorem edge3_symm {A B C : Type*} [DecidableEq A] [DecidableEq B] [DecidableEq C] (g : Modes3) (u v : V3 A B C) : edge3 g u v = edge3 g v u := by
  by_cases h : u=v
  · subst v
    rfl
  · simp only [edge3,if_neg h,if_neg (Ne.symm h)]
    rw [pattern3_symm u v]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem actual3 {A B C : Type*} [Fintype A] [Fintype B] [Fintype C] [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq (Option (Painted3 A B C))] (g : Modes3) (U : Finset (V3 A B C)) (hu : none ∈ U) :
    realized (edge3 g) none U = palette3 g (left3 U) (middle3 U) (right3 U) := by
  ext q
  cases q with
  | none => simp [realized,palette3]
  | some q =>
    rw [mem_realized,rendered3_mem]
    simp only [Option.some_ne_none,false_or]
    constructor
    · rintro ⟨u,hu2,v,hv,hn,e⟩
      cases h : pattern3 u v with
      | none => simp [edge3,hn,h] at e
      | some w => exact ⟨w,(raw3_realized U hu w).mpr ⟨u,hu2,v,hv,hn,h⟩,by simpa [edge3,hn,h] using e⟩
    · rintro ⟨w,hw,e⟩
      obtain ⟨u,hu2,v,hv,hn,h⟩ := (raw3_realized U hu w).mp hw
      exact ⟨u,hu2,v,hv,hn,by simpa [edge3,hn,h] using e⟩

theorem actual3_card {A B C : Type*} [Fintype A] [Fintype B] [Fintype C] [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq (Option (Painted3 A B C))] (g : Modes3) (U : Finset (V3 A B C)) (hu : none ∈ U) :
    (realized (edge3 g) none U).card = g.mass (left3 U).card (middle3 U).card (right3 U).card := by
  rw [actual3 g U hu,palette3_card]

open OMA.S_opg_exact_colorings_of_graphs
open OMA.R_opg_exact_colorings_of_graphs_R2
open OMA.R_opg_exact_colorings_of_graphs_R2_H1_R1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem homogeneous3 {a b d c m : Nat} (g : Modes3) (hn : a+b+d ≤ 2*c)
    (hc : g.mass a b d = c)
    (ok : ∀ i : Fin (a+1), ∀ j : Fin (b+1), ∀ k : Fin (d+1), g.mass i.val j.val k.val ≠ m) : ¬ P c m := by
  classical
  let W := V3 (Fin a) (Fin b) (Fin d)
  let K : Finset (Option (Painted3 (Fin a) (Fin b) (Fin d))) := realized (edge3 g) none (univ : Finset W)
  have belongs (u v : W) : edge3 g u v ∈ K := by
    change edge3 g u v ∈ realized (edge3 g) none univ
    rw [mem_realized]
    by_cases eq : u=v
    · left
      simp [edge3,eq]
    · exact Or.inr ⟨u,mem_univ _,v,mem_univ _,eq,rfl⟩
  let e (u v : W) : ↥K := ⟨edge3 g u v,belongs u v⟩
  have e_base : (e none none).val = none := by simp [e,edge3]
  have lift_mem (U : Finset W) (q : ↥K) :
      q ∈ realized e (e none none) U ↔ q.val ∈ realized (edge3 g) none U := by
    rw [mem_realized,mem_realized]
    constructor
    · rintro (hq | ⟨u,hu,v,hv,ne,col⟩)
      · exact Or.inl ((congrArg (fun z : ↥K => z.val) hq).trans e_base)
      · exact Or.inr ⟨u,hu,v,hv,ne,congrArg (fun z : ↥K => z.val) col⟩
    · rintro (hq | ⟨u,hu,v,hv,ne,col⟩)
      · exact Or.inl (Subtype.ext (hq.trans e_base.symm))
      · exact Or.inr ⟨u,hu,v,hv,ne,Subtype.ext col⟩
  have incl (U : Finset W) : realized (edge3 g) none U ⊆ K := by
    intro q h
    rw [mem_realized] at h
    rcases h with rfl | ⟨u,_,v,_,_,rfl⟩
    · exact Finset.mem_insert_self _ _
    · exact belongs u v
  have im (U : Finset W) :
      (realized e (e none none) U).image Subtype.val = realized (edge3 g) none U := by
    ext q
    rw [mem_image]
    constructor
    · rintro ⟨q',hq,rfl⟩
      exact (lift_mem U q').mp hq
    · intro hq
      exact ⟨⟨q,incl U hq⟩,(lift_mem U ⟨q,incl U hq⟩).mpr hq,rfl⟩
  have whole : K.card = c := by
    change (realized (edge3 g) none (univ : Finset W)).card = c
    rw [actual3_card g _ (mem_univ none)]
    simpa [W,left3,middle3,right3] using hc
  have cardK : Fintype.card ↥K = c := by simpa using whole
  apply avoid_iff_finite.mpr
  apply transfer (V := Fin a ⊕ (Fin b ⊕ Fin d)) (by simpa [Nat.add_assoc] using hn) cardK e
    (fun u v => Subtype.ext (edge3_symm g u v))
  change realized e (e none none) univ = univ ∧
    ∀ U : Finset W, none ∈ U → (realized e (e none none) U).card ≠ m
  constructor
  · ext q
    exact iff_of_true ((lift_mem univ q).mpr q.property) (mem_univ q)
  · intro U hu
    rw [← card_image_of_injective _ Subtype.val_injective, im, actual3_card g U hu]
    have hl : (left3 U).card ≤ a := by simpa using (Finset.card_le_univ (left3 U))
    have hr : (middle3 U).card ≤ b := by simpa using (Finset.card_le_univ (middle3 U))
    have hd : (right3 U).card ≤ d := by simpa using (Finset.card_le_univ (right3 U))
    exact ok ⟨_,Nat.lt_succ_of_le hl⟩ ⟨_,Nat.lt_succ_of_le hr⟩ ⟨_,Nat.lt_succ_of_le hd⟩

end Erickson.Homogeneous.Three
