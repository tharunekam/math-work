import RealStripCuts

namespace FourPointLines.StripCuts
open Finset
open scoped Classical

noncomputable def supportPoint {W : Finset ℝ} (A : Finset W) (hA : A.card = 4)
    (i : Fin 4) : W := (A.orderIsoOfFin hA i).val

theorem realRank_strictMono (W : Finset ℝ) : StrictMono (realRank W) := by
  intro x y hxy
  exact (W.orderIsoOfFin rfl).symm.strictMono hxy

noncomputable def encodeSupport {W : Finset ℝ} (A : Finset W) (hA : A.card = 4) : Ranks :=
  let e := A.orderIsoOfFin hA
  { first := realRank W (supportPoint A hA 0)
    second := realRank W (supportPoint A hA 1)
    third := realRank W (supportPoint A hA 2)
    fourth := realRank W (supportPoint A hA 3)
    first_lt_second := realRank_strictMono W (e.strictMono (show (0 : Fin 4) < 1 by decide))
    second_lt_third := realRank_strictMono W (e.strictMono (show (1 : Fin 4) < 2 by decide))
    third_lt_fourth := realRank_strictMono W (e.strictMono (show (2 : Fin 4) < 3 by decide)) }

theorem onRanks_encodeSupport {W : Finset ℝ} (A : Finset W) (hA : A.card = 4) (i : ℕ) :
    onRanks (encodeSupport A hA) i ↔ ∃ x ∈ A, realRank W x = i := by
  constructor
  · rintro (h | h | h | h)
    · exact ⟨supportPoint A hA 0, (A.orderIsoOfFin hA 0).property, h.symm⟩
    · exact ⟨supportPoint A hA 1, (A.orderIsoOfFin hA 1).property, h.symm⟩
    · exact ⟨supportPoint A hA 2, (A.orderIsoOfFin hA 2).property, h.symm⟩
    · exact ⟨supportPoint A hA 3, (A.orderIsoOfFin hA 3).property, h.symm⟩
  · rintro ⟨x, hx, hxi⟩
    obtain ⟨j, hj⟩ := (A.orderIsoOfFin hA).surjective ⟨x, hx⟩
    have hval : supportPoint A hA j = x := congrArg Subtype.val hj
    have he : realRank W (supportPoint A hA j) = i := (congrArg (realRank W) hval).trans hxi
    fin_cases j
    · exact Or.inl he.symm
    · exact Or.inr (Or.inl he.symm)
    · exact Or.inr (Or.inr (Or.inl he.symm))
    · exact Or.inr (Or.inr (Or.inr he.symm))

theorem rank_mem_encodeSupport {W : Finset ℝ} (A : Finset W) (hA : A.card = 4) (x : W) :
    onRanks (encodeSupport A hA) (realRank W x) ↔ x ∈ A := by
  rw [onRanks_encodeSupport]
  constructor
  · rintro ⟨y, hy, he⟩
    exact realRank_injective W he ▸ hy
  · exact fun hx => ⟨x, hx, rfl⟩

theorem encodeSupport_injective {W : Finset ℝ} {A B : Finset W}
    {ha : A.card = 4} {hb : B.card = 4} (he : encodeSupport A ha = encodeSupport B hb) : A = B := by
  ext x
  rw [← rank_mem_encodeSupport A ha, ← rank_mem_encodeSupport B hb, he]

noncomputable def supportEmbedding {W : Finset ℝ} (D : Finset (Finset W))
    (h4 : ∀ A ∈ D, A.card = 4) : D ↪ Ranks where
  toFun A := encodeSupport A.val (h4 A.val A.property)
  inj' := fun _ _ h => Subtype.ext (encodeSupport_injective h)

noncomputable def codedFamily {W : Finset ℝ} (D : Finset (Finset W))
    (h4 : ∀ A ∈ D, A.card = 4) : Finset Ranks := D.attach.map (supportEmbedding D h4)

theorem codedFamily_card {W : Finset ℝ} (D : Finset (Finset W)) (h4 : ∀ A ∈ D, A.card = 4) :
    (codedFamily D h4).card = D.card := by simp [codedFamily]

def supportsUnique {P : Type*} (D : Finset (Finset P)) : Prop :=
  ∀ A ∈ D, ∀ B ∈ D, ∀ x ∈ A, ∀ y ∈ A, x ≠ y → x ∈ B → y ∈ B → A = B

theorem codedFamily_pairUnique {W : Finset ℝ} (D : Finset (Finset W))
    (h4 : ∀ A ∈ D, A.card = 4) (hD : supportsUnique D) : pairUnique (codedFamily D h4) := by
  intro q hq r hr i j hij hqi hqj hri hrj
  obtain ⟨A, _, rfl⟩ := Finset.mem_map.mp hq
  obtain ⟨B, _, rfl⟩ := Finset.mem_map.mp hr
  obtain ⟨x, hxa, hxi⟩ := (onRanks_encodeSupport A.val (h4 _ A.property) i).mp hqi
  obtain ⟨y, hya, hyj⟩ := (onRanks_encodeSupport A.val (h4 _ A.property) j).mp hqj
  have hxb := (rank_mem_encodeSupport B.val (h4 _ B.property) x).mp (hxi.symm ▸ hri)
  have hyb := (rank_mem_encodeSupport B.val (h4 _ B.property) y).mp (hyj.symm ▸ hrj)
  have hne : x ≠ y := fun he => hij.ne (hxi.symm.trans ((congrArg (realRank W) he).trans hyj))
  have he : A = B := Subtype.ext (hD _ A.property _ B.property x hxa y hya hne hxb hyb)
  rw [he]

noncomputable def crossingSupports {W : Finset ℝ} (D : Finset (Finset W))
    (h4 : ∀ A ∈ D, A.card = 4) (s t v : ℝ) : Finset D := by
  classical
  exact D.attach.filter fun a =>
    let p := supportPoint a.val (h4 _ a.property)
    fourStrips s t v (p 0) (p 1) (p 2) (p 3)

theorem crossingSupports_map {W : Finset ℝ} (D : Finset (Finset W)) (h4 : ∀ A ∈ D, A.card = 4)
    {u : CutTriple} {s t v : ℝ} (hs : realizes W u.1 s) (ht : realizes W u.2.1 t)
    (hv : realizes W u.2.2 v) :
    (crossingSupports D h4 s t v).map (supportEmbedding D h4) = captured (codedFamily D h4) u := by
  classical
  have key (A : D) := cutBox_iff_fourStrips (q := encodeSupport A.val (h4 _ A.property))
    hs ht hv (supportPoint A.val (h4 _ A.property) 0) (supportPoint A.val (h4 _ A.property) 1)
    (supportPoint A.val (h4 _ A.property) 2) (supportPoint A.val (h4 _ A.property) 3)
    rfl rfl rfl rfl
  ext q
  constructor
  · intro h
    obtain ⟨A, hA, rfl⟩ := Finset.mem_map.mp h
    exact Finset.mem_filter.mpr ⟨Finset.mem_map.mpr ⟨A, Finset.mem_attach _ _, rfl⟩,
      (key A).mpr (Finset.mem_filter.mp hA).2⟩
  · intro h
    obtain ⟨hq, hc⟩ := Finset.mem_filter.mp h
    obtain ⟨A, ha, rfl⟩ := Finset.mem_map.mp hq
    exact Finset.mem_map.mpr ⟨A, Finset.mem_filter.mpr ⟨ha, (key A).mp hc⟩, rfl⟩

theorem four_support_strips (W : Finset ℝ) (D : Finset (Finset W)) {m : ℕ}
    (hW : W.card = m + 1) (hD : D.Nonempty) (hm : 0 < m)
    (h4 : ∀ A ∈ D, A.card = 4) (huniq : supportsUnique D) :
    ∃ s t v : ℝ, s < t ∧ t < v ∧
      (W.filter (fun x => s < x ∧ x < t)).card = 2 * D.card / (3 * m) + 1 ∧
      4 * D.card ^ 3 ≤ 27 * m ^ 4 * (crossingSupports D h4 s t v).card := by
  have hc := codedFamily_card D h4
  have hF : (codedFamily D h4).Nonempty := Finset.card_pos.mp (by rw [hc]; exact Finset.card_pos.mpr hD)
  have htop : ∀ q ∈ codedFamily D h4, q.fourth ≤ m := by
    intro q hq
    obtain ⟨A, _, rfl⟩ := Finset.mem_map.mp hq
    let x := supportPoint A.val (h4 _ A.property) 3
    have hx : realRank W x < W.card := ((W.orderIsoOfFin rfl).symm x).isLt
    change realRank W x ≤ m
    omega
  obtain ⟨u, hu, s, t, v, hst, htv, hs, ht, hv, hw, hb⟩ :=
    exists_real_strips_cubic W (codedFamily D h4) hW hF hm htop (codedFamily_pairUnique D h4 huniq)
  have he := congrArg Finset.card (crossingSupports_map D h4 hs ht hv)
  rw [Finset.card_map] at he
  rw [hc, ← he] at hb
  rw [hc] at hw
  simp only [cutCube, Finset.mem_product, Finset.mem_range] at hu
  have hwidth := middle_strip_card (by omega : u.2.1 < W.card) hs ht
  refine ⟨s, t, v, hst, htv, ?_, hb⟩
  rw [hwidth, hw, Nat.add_sub_cancel_left]

abbrev StripPlane := EuclideanSpace ℝ (Fin 2)

noncomputable def abscissa (c : ℝ) (x : StripPlane) : ℝ := x 0 + c * x 1

theorem exists_injective_abscissa (S : Finset StripPlane) :
    ∃ c : ℝ, Set.InjOn (abscissa c) (S : Set StripPlane) := by
  classical
  let bad := (S ×ˢ S).image fun xy => (xy.2 0 - xy.1 0) / (xy.1 1 - xy.2 1)
  obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset bad
  refine ⟨c, ?_⟩
  intro x hx y hy he
  change x 0 + c * x 1 = y 0 + c * y 1 at he
  by_cases hxy : x 1 = y 1
  · have h₀ : x 0 = y 0 := by rw [hxy] at he; linarith
    ext i
    fin_cases i
    · exact h₀
    · exact hxy
  · exfalso
    apply hc
    apply Finset.mem_image.mpr
    refine ⟨(x, y), Finset.mk_mem_product hx hy, ?_⟩
    change (y 0 - x 0) / (x 1 - y 1) = c
    apply (div_eq_iff (sub_ne_zero.mpr hxy)).mpr
    linarith [show c * (x 1 - y 1) = c * x 1 - c * y 1 by ring]

noncomputable def projectedPoint {P : Type*} (S : Finset P) (f : P → ℝ)
    (hi : Set.InjOn f (S : Set P)) : S ↪ (S.image f) where
  toFun x := ⟨f x.val, Finset.mem_image_of_mem f x.property⟩
  inj' := fun a b h => Subtype.ext (hi a.property b.property (congrArg Subtype.val h))

theorem supportsUnique_map {P Q : Type*} (e : P ↪ Q) (D : Finset (Finset P))
    (hD : supportsUnique D) : supportsUnique (D.map (Finset.mapEmbedding e).toEmbedding) := by
  intro A hA B hB x hx y hy hne hxB hyB
  obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hA
  obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hB
  obtain ⟨xx, hxa, rfl⟩ := Finset.mem_map.mp hx
  obtain ⟨yy, hya, rfl⟩ := Finset.mem_map.mp hy
  obtain ⟨x', hxb, he₁⟩ := Finset.mem_map.mp hxB
  obtain ⟨y', hyb, he₂⟩ := Finset.mem_map.mp hyB
  have hb₁ : xx ∈ b := e.injective he₁ ▸ hxb
  have hb₂ : yy ∈ b := e.injective he₂ ▸ hyb
  have he := hD a ha b hb xx hxa yy hya (fun h => hne (congrArg e h)) hb₁ hb₂
  rw [he]

noncomputable def hitSupports {P : Type*} (D : Finset (Finset P)) (f : P → ℝ) (s t v : ℝ) :
    Finset (Finset P) := by
  classical
  exact D.filter fun A => ∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A, ∃ d ∈ A,
    fourStrips s t v (f a) (f b) (f c) (f d)

theorem crossing_le_hit {P : Type*} {W : Finset ℝ} (e : P ↪ W)
    (D : Finset (Finset P)) (s t v : ℝ)
    (h4 : ∀ A ∈ D.map (Finset.mapEmbedding e).toEmbedding, A.card = 4) :
    (crossingSupports _ h4 s t v).card ≤
      (hitSupports D (fun x => (e x : ℝ)) s t v).card := by
  classical
  let D' := D.map (Finset.mapEmbedding e).toEmbedding
  let E := hitSupports D (fun x => (e x : ℝ)) s t v
  let valEmb : D' ↪ Finset W := ⟨Subtype.val, Subtype.val_injective⟩
  have hsub : (crossingSupports D' h4 s t v).map valEmb ⊆
      E.map (Finset.mapEmbedding e).toEmbedding := by
    intro z hz
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hz
    obtain ⟨A, hA, heA⟩ := Finset.mem_map.mp u.property
    apply Finset.mem_map.mpr
    refine ⟨A, Finset.mem_filter.mpr ⟨hA, ?_⟩, heA⟩
    let p := supportPoint u.val (h4 _ u.property)
    have hp (i : Fin 4) : ∃ x ∈ A, e x = p i := by
      apply Finset.mem_map.mp
      rw [show A.map e = u.val from heA]
      exact (u.val.orderIsoOfFin (h4 _ u.property) i).property
    obtain ⟨x₀, h₀, he₀⟩ := hp 0
    obtain ⟨x₁, h₁, he₁⟩ := hp 1
    obtain ⟨x₂, h₂, he₂⟩ := hp 2
    obtain ⟨x₃, h₃, he₃⟩ := hp 3
    have hphi : fourStrips s t v (p 0) (p 1) (p 2) (p 3) := (Finset.mem_filter.mp hu).2
    refine ⟨x₀, h₀, x₁, h₁, x₂, h₂, x₃, h₃, ?_⟩
    change fourStrips s t v (e x₀) (e x₁) (e x₂) (e x₃)
    rw [he₀, he₁, he₂, he₃]
    exact hphi
  simpa only [Finset.card_map] using Finset.card_le_card hsub

theorem plane_four_support_strips (S : Finset StripPlane) (D : Finset (Finset S)) {m : ℕ}
    (hS : S.card = m + 1) (hD : D.Nonempty) (hm : 0 < m)
    (h4 : ∀ A ∈ D, A.card = 4) (huniq : supportsUnique D) :
    ∃ c s t v : ℝ, Set.InjOn (abscissa c) (S : Set StripPlane) ∧ s < t ∧ t < v ∧
      (S.filter (fun x => s < abscissa c x ∧ abscissa c x < t)).card =
        2 * D.card / (3 * m) + 1 ∧
      4 * D.card ^ 3 ≤ 27 * m ^ 4 *
        (hitSupports D (fun x : S => abscissa c x.val) s t v).card := by
  classical
  obtain ⟨c, hi⟩ := exists_injective_abscissa S
  let W := S.image (abscissa c)
  let e : S ↪ W := projectedPoint S (abscissa c) hi
  let B := D.map (Finset.mapEmbedding e).toEmbedding
  have hc : B.card = D.card := Finset.card_map _
  have hB : B.Nonempty := Finset.card_pos.mp (by rw [hc]; exact Finset.card_pos.mpr hD)
  have hW : W.card = m + 1 := (Finset.card_image_of_injOn hi).trans hS
  have hB4 : ∀ A ∈ B, A.card = 4 := by
    intro A hA
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hA
    exact (Finset.card_map e).trans (h4 a ha)
  obtain ⟨s, t, v, hst, htv, hw, hb⟩ :=
    four_support_strips W B hW hB hm hB4 (supportsUnique_map e D huniq)
  rw [hc] at hw hb
  have hmid : (W.filter (fun x => s < x ∧ x < t)).card =
      (S.filter (fun x => s < abscissa c x ∧ abscissa c x < t)).card := by
    rw [show W = S.image (abscissa c) from rfl, Finset.filter_image]
    apply Finset.card_image_of_injOn
    exact fun _ hx _ hy he => hi (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hy).1 he
  exact ⟨c, s, t, v, hi, hst, htv, hmid.symm.trans hw,
    hb.trans (Nat.mul_le_mul_left _ (crossing_le_hit e D s t v hB4))⟩

end FourPointLines.StripCuts
