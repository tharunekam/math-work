import FleetHelpers.BlowupCount

/-! Exact type-transversal counting, including nonuniform physical fibres.
This supplies the pair-side product count used in the disjoint type-pool
construction. Candidate source awaiting pinned compiler and axiom replay. -/

namespace FleetHelpers.TypeTransversalCount

open Finset FleetHelpers.Blowup

variable {V Q : Type*} [Fintype V] [DecidableEq V] [DecidableEq Q]

/-- Select one physical vertex in each prescribed type. -/
abbrev Codes (g : V → Q) (H : Finset (Finset Q)) :=
  (e : ↥H) × ((q : ↥e.val) → {v : V // g v = q.val})

noncomputable def encode (g : V → Q) (H : Finset (Finset Q))
    (c : Codes g H) : Finset V := by
  classical
  exact c.1.val.attach.image (fun q => (c.2 q).val)

theorem encode_type (g : V → Q) (H : Finset (Finset Q))
    (c : Codes g H) : (encode g H c).image g = c.1.val := by
  classical
  ext q
  constructor
  · intro h
    obtain ⟨v,hv,hq⟩ := mem_image.mp h
    obtain ⟨u,_,hu⟩ := mem_image.mp hv
    have eq : u.val = q := (c.2 u).property.symm.trans (congrArg g hu |>.trans hq)
    exact eq ▸ u.property
  · intro hq
    let u : ↥c.1.val := ⟨q,hq⟩
    exact mem_image.mpr ⟨(c.2 u).val,
      mem_image.mpr ⟨u,mem_attach _ _,rfl⟩,(c.2 u).property⟩

theorem encode_injOn (g : V → Q) (H : Finset (Finset Q))
    (c : Codes g H) : Set.InjOn g (encode g H c : Set V) := by
  classical
  intro v hv w hw h
  obtain ⟨q,_,hq⟩ := mem_image.mp hv
  obtain ⟨u,_,hu⟩ := mem_image.mp hw
  have eq : q = u := Subtype.ext (by
    calc
      q.val = g (c.2 q).val := (c.2 q).property.symm
      _ = g v := congrArg g hq
      _ = g w := h
      _ = g (c.2 u).val := (congrArg g hu).symm
      _ = u.val := (c.2 u).property)
  subst u
  exact hq.symm.trans hu

theorem encode_injective (g : V → Q) (H : Finset (Finset Q)) :
    Function.Injective (encode g H) := by
  classical
  rintro ⟨e,f⟩ ⟨e',f'⟩ h
  have he : e = e' := Subtype.ext (by
    simpa only [encode_type] using congrArg (Finset.image g) h)
  subst e'
  have hf : f = f' := by
    funext q
    apply Subtype.ext
    have vmem : (f q).val ∈ encode g H ⟨e,f⟩ :=
      mem_image.mpr ⟨q,mem_attach _ _,rfl⟩
    rw [h] at vmem
    obtain ⟨u,_,hu⟩ := mem_image.mp vmem
    have eq : u = q := Subtype.ext
      ((f' u).property.symm.trans ((congrArg g hu).trans (f q).property))
    subst u
    exact hu.symm
  subst f'
  rfl

/-- A lift edge is recovered by choosing the unique physical vertex of
each type appearing in its image. -/
theorem image_encode (g : V → Q) (H : Finset (Finset Q))
    {p : ℕ} (uniform : H.IsUniform p) :
    (univ : Finset (Codes g H)).image (encode g H) = liftFamily g H p := by
  classical
  ext T
  constructor
  · intro hT
    obtain ⟨c,_,rfl⟩ := mem_image.mp hT
    have hc := encode_injOn g H c
    have size : (encode g H c).card = p := by
      rw [← card_image_of_injOn hc, encode_type]
      exact uniform _ c.1.property
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,size⟩,
      hc, (encode_type g H c).symm ▸ c.1.property⟩
  · intro hT
    obtain ⟨_,inj,mem⟩ := mem_filter.mp hT
    let e : ↥H := ⟨T.image g,mem⟩
    have witness (q : ↥e.val) : ∃ v ∈ T, g v = q.val :=
      mem_image.mp q.property
    let f (q : ↥e.val) : {v : V // g v = q.val} :=
      ⟨Classical.choose (witness q), (Classical.choose_spec (witness q)).2⟩
    have fmem (q : ↥e.val) : (f q).val ∈ T :=
      (Classical.choose_spec (witness q)).1
    refine mem_image.mpr ⟨⟨e,f⟩,mem_univ _,?_⟩
    ext v
    constructor
    · intro hv
      obtain ⟨q,_,rfl⟩ := mem_image.mp hv
      exact fmem q
    · intro hv
      let q : ↥e.val := ⟨g v,mem_image.mpr ⟨v,hv,rfl⟩⟩
      exact mem_image.mpr ⟨q,mem_attach _ _,inj (fmem q) hv (f q).property⟩

/-- Every type set contributes the product of the sizes of its fibres.
No assumption of equal fibre sizes or nonempty fibres is necessary. -/
theorem card_liftFamily (g : V → Q) (H : Finset (Finset Q))
    {p : ℕ} (uniform : H.IsUniform p) :
    (liftFamily g H p).card =
      ∑ e : ↥H, ∏ q : ↥e.val, Fintype.card {v : V // g v = q.val} := by
  classical
  rw [← image_encode g H uniform, card_image_of_injective _ (encode_injective g H),
    card_univ]
  simp only [Codes, Fintype.card_sigma, Fintype.card_pi]

end FleetHelpers.TypeTransversalCount
