import HullPlane

namespace OMA.S_mo_460505.ClosedRestriction

open PlaneIntersection

variable {S : Type} {L : Set (Set S)} {F : Set S}

/-- A line in the subtype is a set whose image is a complete ambient line. -/
def lines (L : Set (Set S)) (F : Set S) : Set (Set F) :=
  {a | Subtype.val '' a ∈ L}

private theorem recover {D : Set S} (hD : D ⊆ F) :
    (Subtype.val : F → S) '' (Subtype.val ⁻¹' D) = D :=
  Set.image_preimage_eq_of_subset (fun x hx => ⟨⟨x, hD hx⟩, rfl⟩)

private theorem val_mem_image {A : Set F} {x : F} :
    x.val ∈ Subtype.val '' A ↔ x ∈ A := by
  constructor
  · rintro ⟨y, hy, he⟩
    exact (show y = x from Subtype.ext he) ▸ hy
  · exact fun hx => ⟨x, hx, rfl⟩

private theorem lift_line {D : Set S} (hD : D ∈ L) (hDF : D ⊆ F) :
    (Subtype.val : F → S) ⁻¹' D ∈ lines L F := by
  change Subtype.val '' (Subtype.val ⁻¹' D : Set F) ∈ L
  rw [recover hDF]
  exact hD

theorem restrict_linear (hF : IsClosed L F) (hL : IsLinearSpace L) :
    IsLinearSpace (lines L F) := by
  constructor
  · intro a ha
    obtain ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, hxy⟩ := hL.1 (Subtype.val '' a) ha
    exact ⟨x, hx, y, hy, fun e => hxy (congrArg Subtype.val e)⟩
  · intro x y hxy
    have hne : x.val ≠ y.val := fun e => hxy (Subtype.ext e)
    obtain ⟨D, ⟨hD, hxD, hyD⟩, hu⟩ := hL.2 x.val y.val hne
    have hDF := hF D hD x.val x.property y.val y.property hne hxD hyD
    refine ⟨Subtype.val ⁻¹' D, ⟨lift_line hD hDF, hxD, hyD⟩, ?_⟩
    rintro a ⟨ha, hxa, hya⟩
    apply Set.image_injective.mpr (Subtype.coe_injective : Function.Injective (Subtype.val : F → S))
    rw [recover hDF]
    exact hu _ ⟨ha, ⟨x, hxa, rfl⟩, ⟨y, hya, rfl⟩⟩

theorem closed_preimage {D : Set S} (hD : IsClosed L D) :
    IsClosed (lines L F) (Subtype.val ⁻¹' D) := by
  intro a ha x hx y hy hxy hxa hya w hw
  exact hD _ ha x.val hx y.val hy (fun e => hxy (Subtype.ext e))
    ⟨x, hxa, rfl⟩ ⟨y, hya, rfl⟩ ⟨w, hw, rfl⟩

theorem closed_image (hF : IsClosed L F) {C : Set F} (hC : IsClosed (lines L F) C) :
    IsClosed L (Subtype.val '' C) := by
  rintro D hD _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy hxD hyD w hw
  have hDF := hF D hD x.val x.property y.val y.property hxy hxD hyD
  let u : F := ⟨w, hDF hw⟩
  have hu : u ∈ C := hC (Subtype.val ⁻¹' D) (lift_line hD hDF) x hx y hy
    (fun e => hxy (congrArg Subtype.val e)) hxD hyD (show u ∈ Subtype.val ⁻¹' D from hw)
  exact ⟨u, hu, rfl⟩

/-- Closing a subset inside a closed subspace produces exactly its ambient hull. -/
theorem image_hull (hF : IsClosed L F) (A : Set F) :
    Subtype.val '' hull (lines L F) A = hull L (Subtype.val '' A) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩
    have inside : A ⊆ Subtype.val ⁻¹' hull L (Subtype.val '' A) :=
      fun y hy => subset_hull _ ⟨y, hy, rfl⟩
    exact hull_subset_closed inside (closed_preimage (hull_isClosed _)) hx
  · exact hull_subset_closed (Set.image_mono (subset_hull _))
      (closed_image hF (hull_isClosed A))

theorem image_collinear {A : Set F} (h : Collinear (lines L F) A) :
    Collinear L (Subtype.val '' A) := by
  obtain ⟨a, ha, hAa⟩ := h
  exact ⟨Subtype.val '' a, ha, Set.image_mono hAa⟩

theorem collinear_of_image (hF : IsClosed L F) {A : Set F} {x y : F}
    (hx : x ∈ A) (hy : y ∈ A) (hxy : x ≠ y) (h : Collinear L (Subtype.val '' A)) :
    Collinear (lines L F) A := by
  obtain ⟨D, hD, hAD⟩ := h
  have hDF := hF D hD x.val x.property y.val y.property (fun e => hxy (Subtype.ext e))
    (hAD ⟨x, hx, rfl⟩) (hAD ⟨y, hy, rfl⟩)
  exact ⟨Subtype.val ⁻¹' D, lift_line hD hDF, fun a ha => hAD ⟨a, ha, rfl⟩⟩

theorem image_plane (hF : IsClosed L F) {P : Set F} (hP : IsPlane (lines L F) P) :
    IsPlane L (Subtype.val '' P) := by
  obtain ⟨x, y, z, hxy, hxz, hyz, hn, rfl⟩ := hP
  refine ⟨x.val, y.val, z.val, (fun e => hxy (Subtype.ext e)),
    (fun e => hxz (Subtype.ext e)), (fun e => hyz (Subtype.ext e)), ?_, ?_⟩
  · intro h
    apply hn
    apply collinear_of_image hF (x := x) (y := y) (by simp) (by simp) hxy
    simpa only [Set.image_insert_eq, Set.image_singleton] using h
  · simp only [image_hull hF, Set.image_insert_eq, Set.image_singleton]

theorem restrict_balanced (hF : IsClosed L F) (hb : IsBalanced L) :
    IsBalanced (lines L F) := by
  have sizes (A : Set F) : (Subtype.val '' A).ncard = A.ncard :=
    Set.ncard_image_of_injective _ Subtype.coe_injective
  constructor
  · intro a ha b hb'
    exact (sizes a).symm.trans ((hb.1 _ ha _ hb').trans (sizes b))
  · intro p q hp hq
    exact (sizes p).symm.trans ((hb.2 _ _ (image_plane hF hp) (image_plane hF hq)).trans (sizes q))

theorem restrict_lobachevsky (hF : IsClosed L F) (hLo : IsLobachevsky L) :
    IsLobachevsky (lines L F) := by
  intro P hP a ha haP x hx
  have hx' : x.val ∈ (Subtype.val '' P) \ (Subtype.val '' a) :=
    ⟨val_mem_image.mpr hx.1, fun h => hx.2 (val_mem_image.mp h)⟩
  obtain ⟨D, hD, E, hE, hne, hxD, hxE, hDsub, hEsub⟩ :=
    hLo _ (image_plane hF hP) _ ha (Set.image_mono haP) x.val hx'
  have hPF : Subtype.val '' P ⊆ F := by
    rintro _ ⟨u, _, rfl⟩
    exact u.property
  have hDF : D ⊆ F := fun _ hw => hPF (hDsub hw).1
  have hEF : E ⊆ F := fun _ hw => hPF (hEsub hw).1
  have subs {M : Set S} (hm : M ⊆ (Subtype.val '' P) \ (Subtype.val '' a)) :
      Subtype.val ⁻¹' M ⊆ P \ a := by
    intro y hy
    exact ⟨val_mem_image.mp (hm hy).1, fun h => (hm hy).2 (val_mem_image.mpr h)⟩
  refine ⟨Subtype.val ⁻¹' D, lift_line hD hDF, Subtype.val ⁻¹' E, lift_line hE hEF,
    ?_, hxD, hxE, subs hDsub, subs hEsub⟩
  intro he
  apply hne
  exact (recover hDF).symm.trans
    ((congrArg (fun U : Set F => Subtype.val '' U) he).trans (recover hEF))

/-- Restrict to the hull of any four points on no ambient line or plane. -/
theorem witness_of_noncoplanar_four [Finite S] (hL : IsLinearSpace L)
    (hb : IsBalanced L) (hLo : IsLobachevsky L) {x y z w : S}
    (hd : [x,y,z,w].Nodup) (hn : ¬ Collinear L {x,y,z,w})
    (hp : ∀ P, IsPlane L P → ¬ ({x,y,z,w} : Set S) ⊆ P) :
    ∃ (T : Type) (_ : Fintype T) (M : Set (Set T)),
      IsLinearSpace M ∧ IsThreeDim M ∧ IsBalanced M ∧ IsLobachevsky M := by
  classical
  let A : Set S := {x,y,z,w}
  let F := hull L A
  have hF : IsClosed L F := hull_isClosed _
  have hAF : A ⊆ F := subset_hull _
  let X : F := ⟨x, hAF (by simp [A])⟩
  let Y : F := ⟨y, hAF (by simp [A])⟩
  let Z : F := ⟨z, hAF (by simp [A])⟩
  let W : F := ⟨w, hAF (by simp [A])⟩
  let B : Set F := {X,Y,Z,W}
  have hBA : Subtype.val '' B = A := by
    simp only [B, A, X, Y, Z, W, Set.image_insert_eq, Set.image_singleton]
  letI : Fintype F := Fintype.ofFinite F
  refine ⟨F, inferInstance, lines L F, restrict_linear hF hL, ?_, restrict_balanced hF hb,
    restrict_lobachevsky hF hLo⟩
  refine ⟨X,Y,Z,W, List.Nodup.of_map Subtype.val hd, ?_, ?_, ?_⟩
  · intro hc
    have hh := image_collinear (A := B) hc
    rw [hBA] at hh
    exact hn hh
  · intro P hP hBP
    apply hp _ (image_plane hF hP)
    change A ⊆ Subtype.val '' P
    rw [← hBA]
    exact Set.image_mono hBP
  · change hull (lines L F) B = Set.univ
    apply Set.image_injective.mpr (Subtype.coe_injective : Function.Injective (Subtype.val : F → S))
    rw [image_hull hF, hBA]
    change F = (Subtype.val : F → S) '' Set.univ
    apply Set.Subset.antisymm
    · intro u hu
      exact ⟨⟨u, hu⟩, Set.mem_univ _, rfl⟩
    · rintro _ ⟨u, _, rfl⟩
      exact u.property

/-- An exterior point and a noncollinear triangle suffice, with no bound on
the number of planes through a line or on the number of ambient points. -/
theorem witness_of_triangle_exterior [Finite S] (hL : IsLinearSpace L)
    (hb : IsBalanced L) (hLo : IsLobachevsky L) {x y z w : S}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (hn : ¬ Collinear L {x,y,z})
    (hw : w ∉ hull L {x,y,z}) :
    ∃ (T : Type) (_ : Fintype T) (M : Set (Set T)),
      IsLinearSpace M ∧ IsThreeDim M ∧ IsBalanced M ∧ IsLobachevsky M := by
  have escape {u : S} (hu : u ∈ ({x,y,z} : Set S)) : u ≠ w :=
    fun e => hw (e ▸ subset_hull _ hu)
  have hsub : ({x,y,z} : Set S) ⊆ {x,y,z,w} := by
    intro u hu
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu ⊢
    tauto
  have hP : IsPlane L (hull L {x,y,z}) := ⟨x,y,z,hxy,hxz,hyz,hn,rfl⟩
  apply witness_of_noncoplanar_four (x := x) (y := y) (z := z) (w := w) hL hb hLo
  · have hxw : x ≠ w := escape (by simp)
    have hyw : y ≠ w := escape (by simp)
    have hzw : z ≠ w := escape (by simp)
    simp [hxy,hxz,hyz,hxw,hyw,hzw]
  · rintro ⟨a, ha, hAa⟩
    exact hn ⟨a, ha, hsub.trans hAa⟩
  · intro Q hQ hAQ
    have hPQ : hull L {x,y,z} ⊆ Q := hull_subset_closed (hsub.trans hAQ) (plane_isClosed hQ)
    have he := Set.eq_of_subset_of_ncard_le hPQ (hb.2 Q _ hQ hP).le
    apply hw
    rw [he]
    exact hAQ (by simp)

#print axioms restrict_linear
#print axioms image_hull
#print axioms image_plane
#print axioms restrict_balanced
#print axioms restrict_lobachevsky
#print axioms witness_of_noncoplanar_four
#print axioms witness_of_triangle_exterior

end OMA.S_mo_460505.ClosedRestriction
