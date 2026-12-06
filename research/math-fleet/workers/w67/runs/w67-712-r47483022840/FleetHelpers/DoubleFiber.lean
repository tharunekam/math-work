import FleetHelpers.LinkExtension

namespace FleetHelpers.LinkExtension

open Finset FleetHelpers.Blowup

variable {V W : Type*} [Fintype V] [DecidableEq V] [DecidableEq W]

/-- Add two points of one colour to a transversal edge of its lower-rank link. -/
theorem add_pair {f : V → W} (H : Finset (Finset W)) {L : W → Finset (Finset W)}
    {r : ℕ} (hr : 2 ≤ r) {x y : V} (distinct : x ≠ y) (same : f x = f y)
    {T : Finset V} (link : T ∈ liftFamily f (L (f x)) (r-2))
    (apart : ∀ v ∈ T, f v ≠ f x) : insert x (insert y T) ∈ family f H L r := by
  classical
  obtain ⟨size,inj,_⟩ := mem_filter.mp link
  have tr := (mem_powersetCard.mp size).2
  have noX : x ∉ T := fun hx => apart x hx rfl
  have noY : y ∉ T := fun hy => apart y hy same.symm
  have noXY : x ∉ insert y T := by simp [distinct,noX]
  have card : (insert x (insert y T)).card = r := by
    rw [card_insert_of_notMem noXY,card_insert_of_notMem noY,tr]
    omega
  refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,card⟩,?_,?_⟩
  · intro injective
    exact (distinct (injective (by simp) (by simp) same)).elim
  · intro a ha b hb ab eq U hU na nb
    have pair : (a=x ∧ b=y) ∨ (a=y ∧ b=x) := by
      simp only [mem_insert] at ha hb
      rcases ha with ax|ay|aa
      · subst a
        rcases hb with bx|by'|bb
        · exact (ab bx.symm).elim
        · exact Or.inl ⟨rfl,by'⟩
        · exact (apart _ bb eq.symm).elim
      · subst a
        rcases hb with bx|by'|bb
        · exact Or.inr ⟨rfl,bx⟩
        · exact (ab by'.symm).elim
        · exact (apart _ bb (eq.symm.trans same.symm)).elim
      · rcases hb with bx|by'|bb
        · subst b
          exact (apart _ aa eq).elim
        · subst b
          exact (apart _ aa (eq.trans same.symm)).elim
        · exact (ab (inj aa bb eq)).elim
    obtain ⟨sub,sz⟩ := mem_powersetCard.mp hU
    have absent : x ∉ U ∧ y ∉ U ∧ f a = f x := by
      rcases pair with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact ⟨na,nb,rfl⟩
      · exact ⟨nb,na,same.symm⟩
    have subT : U ⊆ T := by
      intro j hj
      rcases mem_insert.mp (sub hj) with jx|rest
      · exact (absent.1 (jx ▸ hj)).elim
      rcases mem_insert.mp rest with jy|inside
      · exact (absent.2.1 (jy ▸ hj)).elim
      exact inside
    rw [eq_of_subset_of_card_le subT (by omega),absent.2.2]
    exact link

variable {t : ℕ}

noncomputable def doubleEdge (i : W) (J : Finset (Fin t)) (e : Finset W)
    (g : ↥e → Fin t) : Finset (W × Fin t) := J.image (Prod.mk i) ∪ sectionEdge e g

theorem double_mem_iff {i v : W} {j : Fin t} {J : Finset (Fin t)} {e : Finset W}
    {g : ↥e → Fin t} :
    (v,j) ∈ doubleEdge i J e g ↔ (v=i ∧ j ∈ J) ∨ ∃ h : v ∈ e, g ⟨v,h⟩=j := by
  classical
  rw [doubleEdge,mem_union,mem_sectionEdge]
  refine or_congr ?_ Iff.rfl
  constructor
  · intro h
    obtain ⟨z,hz,eq⟩ := mem_image.mp h
    exact ⟨(congrArg Prod.fst eq).symm,congrArg Prod.snd eq ▸ hz⟩
  · rintro ⟨rfl,h⟩
    exact mem_image.mpr ⟨j,h,rfl⟩

noncomputable def fiber (G : Finset (W × Fin t)) (i : W) : Finset (Fin t) :=
  univ.filter fun j => (i,j) ∈ G

theorem source_fiber {i : W} (J : Finset (Fin t)) {e : Finset W} (g : ↥e → Fin t)
    (outside : i ∉ e) : fiber (doubleEdge i J e g) i = J := by
  classical
  ext j
  simp [fiber,double_mem_iff,outside]

theorem other_fiber {i v : W} (J : Finset (Fin t)) {e : Finset W} (g : ↥e → Fin t)
    (different : v ≠ i) : (fiber (doubleEdge i J e g) v).card ≤ 1 := by
  classical
  apply card_le_one.mpr
  intro a ha b hb
  have only {j : Fin t} (hj : j ∈ fiber (doubleEdge i J e g) v) : ∃ h : v∈e, g ⟨v,h⟩=j := by
    rcases double_mem_iff.mp (mem_filter.mp hj).2 with wrong|hit
    · exact (different wrong.1).elim
    · exact hit
  obtain ⟨h₁,eq₁⟩ := only ha
  obtain ⟨_,eq₂⟩ := only hb
  exact eq₁.symm.trans eq₂

theorem recover_section {i : W} (J : Finset (Fin t)) {e : Finset W} (g : ↥e → Fin t)
    (outside : i ∉ e) :
    (doubleEdge i J e g).filter (fun v => v.1 ≠ i) = sectionEdge e g := by
  classical
  ext ⟨v,j⟩
  rw [mem_filter,double_mem_iff,mem_sectionEdge]
  constructor
  · rintro ⟨h,sep⟩
    exact h.resolve_left (fun both => sep both.1)
  · intro h
    exact ⟨Or.inr h,fun eq => outside (eq ▸ h.choose)⟩

theorem double_in_family [Fintype W] (H : Finset (Finset W)) {L : W → Finset (Finset W)}
    {r : ℕ} (hr : 2 ≤ r) (i : W) {J : Finset (Fin t)} (two : J.card=2)
    {e : Finset W} (edge : e ∈ L i) (size : e.card=r-2) (outside : i∉e)
    (g : ↥e → Fin t) : doubleEdge i J e g ∈ family Prod.fst H L r := by
  classical
  obtain ⟨a,b,ab,rfl⟩ := card_eq_two.mp two
  have diff : (i,a) ≠ (i,b) := fun eq => ab (congrArg Prod.snd eq)
  have tail := sectionEdge_mem_liftFamily edge size g
  have sep : ∀ v ∈ sectionEdge e g, v.1 ≠ i := by
    rintro ⟨j,s⟩ hj eq
    exact outside (eq ▸ (mem_sectionEdge.mp hj).choose)
  have h := add_pair H hr diff (show (i,a).1=(i,b).1 from rfl) tail sep
  simpa [doubleEdge] using h

end FleetHelpers.LinkExtension
