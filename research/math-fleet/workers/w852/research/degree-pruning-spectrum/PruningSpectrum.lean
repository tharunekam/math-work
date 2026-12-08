import RaylessDegreeBounds

/-! Exact exhaustion spectrum at prescribed cardinality and maximum degree. -/

namespace DegreePruning

open Cardinal Ordinal Set SimpleGraph
open scoped Cardinal

variable {V I : Type}

/-- A disjoint union of copies on a Cartesian carrier. -/
def copiesOf (I : Type) (G : SimpleGraph V) : SimpleGraph (I × V) where
  Adj x y := x.1 = y.1 ∧ G.Adj x.2 y.2
  symm := ⟨fun _ _ h => ⟨h.1.symm,G.symm.symm _ _ h.2⟩⟩
  loopless := ⟨fun x h => G.loopless.irrefl x.2 h.2⟩

theorem copies_rayless (G : SimpleGraph V) (hr : ¬ OrdinalRay.HasRay G) :
    ¬ OrdinalRay.HasRay (copiesOf I G) := by
  rintro ⟨f,inj,adj⟩
  have same (n : ℕ) : (f n).1 = (f 0).1 := by
    induction n with
    | zero => rfl
    | succ n ih => exact (adj n).1.symm.trans ih
  apply hr
  refine ⟨fun n => (f n).2,?_,fun n => (adj n).2⟩
  intro i j hij
  exact inj (Prod.ext ((same i).trans (same j).symm) hij)

theorem copy_neighborhood_card (G : SimpleGraph V) (x : I × V) (S : Set V) :
    #((copiesOf I G).neighborSet x ∩ (Prod.snd ⁻¹' S) : Set (I × V)) =
      #(G.neighborSet x.2 ∩ S : Set V) := by
  apply Cardinal.mk_congr
  refine ⟨fun y => ⟨y.val.2,y.property.1.2,y.property.2⟩,
    fun y => ⟨(x.1,y.val),⟨rfl,y.property.1⟩,y.property.2⟩,?_,?_⟩
  · intro y
    apply Subtype.ext
    exact Prod.ext y.property.1.1 rfl
  · intro y
    rfl

theorem copy_degree (G : SimpleGraph V) (x : I × V) :
    #((copiesOf I G).neighborSet x) = #(G.neighborSet x.2) := by
  simpa only [Set.preimage_univ,Set.inter_univ] using copy_neighborhood_card G x Set.univ

theorem copy_layer (κ : Cardinal) (G : SimpleGraph V) (a : Ordinal) :
    layer κ (copiesOf I G).neighborSet Set.univ a =
      Prod.snd ⁻¹' layer κ G.neighborSet Set.univ a := by
  induction a using Ordinal.limitRecOn with
  | zero => simp only [zero_layer,Set.preimage_univ]
  | add_one a ih =>
    rw [successor_layer,successor_layer,ih]
    ext x
    change (_ ∧ κ ≤ #((copiesOf I G).neighborSet x ∩
      (Prod.snd ⁻¹' layer κ G.neighborSet Set.univ a) : Set (I × V))) ↔
      (_ ∧ κ ≤ #(G.neighborSet x.2 ∩ layer κ G.neighborSet Set.univ a : Set V))
    simp only [copy_neighborhood_card,Set.mem_preimage]
  | limit a lim ih =>
    rw [limit_layer κ _ _ lim,limit_layer κ _ _ lim,Set.preimage_iInter]
    exact congrArg (fun u : Set.Iio a → Set (I × V) => ⋂ b, u b)
      (funext fun b => ih b.val b.property)

theorem copies_exhaust {κ : Cardinal} {δ : Ordinal} (G : SimpleGraph V) (i : I)
    (hist : ExhaustsAt κ G.neighborSet δ) : ExhaustsAt κ (copiesOf I G).neighborSet δ := by
  constructor
  · rw [copy_layer,hist.1,Set.preimage_empty]
  · intro a ha
    obtain ⟨v,live⟩ := hist.2 a ha
    rw [copy_layer]
    exact ⟨(i,v),live⟩

/-- All three cardinal parameters are arbitrary infinite cardinals in order,
including singular thresholds and singular degree and size bounds. -/
theorem exhaustion_spectrum (κ μ ν : Cardinal) (hi : ℵ₀ ≤ κ) (km : κ ≤ μ)
    (ml : μ ≤ ν) (δ : Ordinal) :
    (∃ (V : Type) (G : SimpleGraph V), #V = ν ∧ ¬ OrdinalRay.HasRay G ∧
      (∀ v, #(G.neighborSet v) ≤ μ) ∧ ExhaustsAt κ G.neighborSet δ) ↔
      0 < δ ∧ δ ≤ (Order.succ μ).ord ∧ δ.card ≤ ν := by
  classical
  have hm := hi.trans km
  have hl := hm.trans ml
  constructor
  · rintro ⟨V,G,size,hr,deg,hist⟩
    have nz : Nonempty V := Cardinal.mk_ne_zero_iff.mp
      (ne_of_gt ((Cardinal.aleph0_pos.trans_le hl).trans_eq size.symm))
    simpa only [size] using exhaustion_bounds hi hm G nz hr deg hist
  · rintro ⟨pos,cutoff,card⟩
    let rel : δ.ToType → δ.ToType → Prop := (· < ·)
    let r := Ordinal.typein rel
    have whole : Ordinal.type rel = δ := Ordinal.type_toType δ
    have below (j : δ.ToType) : r j < δ := (Ordinal.typein_lt_type rel j).trans_eq whole
    have onto (a : Ordinal) (ha : a < δ) : ∃ i, r i = a :=
      Ordinal.typein_surj rel (ha.trans_eq whole.symm)
    obtain ⟨root,_⟩ := onto 0 pos
    have fills (j : δ.ToType) (a : Ordinal) (h : a < r j) := onto a (h.trans (below j))
    let V := List (δ.ToType × μ.out)
    let G : SimpleGraph V := word_graph r root
    have nb : κ ≤ #μ.out := km.trans_eq μ.mk_out.symm
    have nzμ : Nonempty μ.out := Cardinal.mk_ne_zero_iff.mp
      (ne_of_gt ((Cardinal.aleph0_pos.trans_le hm).trans_eq μ.mk_out.symm))
    obtain ⟨letter⟩ := nzμ
    have hist : ExhaustsAt κ G.neighborSet δ := by
      constructor
      · change layer κ (wordNeighbors r root) Set.univ δ = _
        rw [word_profile κ hi nb r root fills δ]
        exact Set.eq_empty_iff_forall_notMem.mpr (fun v hv => (below (label root v)).not_ge hv)
      · intro a ha
        change (layer κ (wordNeighbors r root) Set.univ a).Nonempty
        rw [word_profile κ hi nb r root fills a]
        obtain ⟨j,eq⟩ := onto a ha
        exact ⟨[(j,letter)],eq.ge⟩
    have deg (v : V) : #(G.neighborSet v) ≤ μ :=
      ordinal_word_degree μ hm μ.mk_out.le cutoff root v
    have sizeV : #V ≤ ν := by
      apply (Cardinal.mk_list_le_max _).trans
      apply max_le hl
      rw [Cardinal.mk_prod,Cardinal.mk_toType,Cardinal.mk_out]
      exact (mul_le_mul card ml (zero_le _) (zero_le _)).trans_eq (Cardinal.mul_eq_self hl)
    have nzν : Nonempty ν.out := Cardinal.mk_ne_zero_iff.mp
      (ne_of_gt ((Cardinal.aleph0_pos.trans_le hl).trans_eq ν.mk_out.symm))
    obtain ⟨i⟩ := nzν
    refine ⟨ν.out × V,copiesOf ν.out G,?_,copies_rayless G (word_rayless r root),
      fun x => (copy_degree G x).le.trans (deg x.2),copies_exhaust G i hist⟩
    rw [Cardinal.mk_prod,Cardinal.mk_out]
    apply le_antisymm
    · exact (mul_le_mul le_rfl sizeV (zero_le _) (zero_le _)).trans_eq (Cardinal.mul_eq_self hl)
    · have one : (1 : Cardinal) ≤ #V := Cardinal.one_le_iff_ne_zero.mpr
        (Cardinal.mk_ne_zero_iff.mpr (show Nonempty V from ⟨[]⟩))
      simpa only [mul_one] using mul_le_mul_of_nonneg_left one (zero_le ν)

end DegreePruning
