import Mathlib.Data.Finset.Sum
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic

namespace Erdos165.LocalizedPuncturePools

variable {V U : Type*} [DecidableEq V] [DecidableEq U]

def Independent (E : V → V → Prop) (S : Finset V) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, ¬ E u v

def RankLE (E : V → V → Prop) (W : Finset V) (a : ℕ) : Prop :=
  ∀ I ⊆ W, Independent E I → I.card ≤ a

structure TriangleFree (E : V → V → Prop) : Prop where
  symm : ∀ u v, E u v → E v u
  irrefl : ∀ u, ¬ E u u
  noTriangle : ∀ u v w, E u v → E v w → E w u → False

/-- Attach a gadget vertex to precisely its prescribed old neighborhood. -/
def graft (E : V → V → Prop) (F : U → U → Prop) (P : U → Finset V) :
    V ⊕ U → V ⊕ U → Prop
  | .inl x, .inl y => E x y
  | .inl x, .inr p => x ∈ P p
  | .inr p, .inl x => x ∈ P p
  | .inr p, .inr q => F p q

/-- Mixed triangles are excluded by independence of individual neighborhoods
and disjointness of the neighborhoods assigned to adjacent gadget vertices. -/
theorem graft_triangleFree (E : V → V → Prop) (F : U → U → Prop)
    (P : U → Finset V) (hE : TriangleFree E) (hF : TriangleFree F)
    (hP : ∀ p, Independent E (P p))
    (hd : ∀ p q, F p q → Disjoint (P p) (P q)) :
    TriangleFree (graft E F P) := by
  constructor
  · intro x y h
    rcases x with x | x <;> rcases y with y | y
    · exact hE.symm _ _ h
    · exact h
    · exact h
    · exact hF.symm _ _ h
  · intro x
    rcases x with x | x
    · exact hE.irrefl x
    · exact hF.irrefl x
  · intro x y z hxy hyz hzx
    rcases x with x | x <;> rcases y with y | y <;> rcases z with z | z
    · exact hE.noTriangle _ _ _ hxy hyz hzx
    · exact hP z x hzx y hyz hxy
    · exact hP y z hyz x hxy hzx
    · exact Finset.disjoint_left.mp (hd y z hyz) hxy hzx
    · exact hP x y hxy z hzx hyz
    · exact Finset.disjoint_left.mp (hd z x hzx) hyz hxy
    · exact Finset.disjoint_left.mp (hd x y hxy) hzx hyz
    · exact hF.noTriangle _ _ _ hxy hyz hzx


/-- Avoiding the union of a family entails avoiding each member. -/
theorem avoid_member (W I : Finset V) (J : Finset U) (P : U → Finset V)
    (hI : I ⊆ W \ J.biUnion P) {p : U} (hp : p ∈ J) :
    I ⊆ W \ P p := by
  intro x hx
  obtain ⟨hw, hn⟩ := Finset.mem_sdiff.mp (hI hx)
  refine Finset.mem_sdiff.mpr ⟨hw, ?_⟩
  intro hxP
  exact hn (Finset.mem_biUnion.mpr ⟨p, hp, hxP⟩)

/-- If an admissible triangle-free graft exceeds a rank-a order envelope,
an independent nonempty gadget set has an old-part witness avoiding the
UNION of its assigned neighborhoods. Unlike a single-blocker test,
this captures every obstruction to the rank cap. -/
theorem oversized_graft_witness (E : V → V → Prop) (F : U → U → Prop)
    (P : U → Finset V) (W : Finset V) (K : Finset U) (a n : ℕ)
    (hE : TriangleFree E) (hF : TriangleFree F)
    (hP : ∀ p, Independent E (P p))
    (hdisj : ∀ p q, F p q → Disjoint (P p) (P q))
    (hW : RankLE E W a)
    (horder : ∀ (R : V ⊕ U → V ⊕ U → Prop) (T : Finset (V ⊕ U)),
      TriangleFree R → RankLE R T a → T.card ≤ n)
    (hsize : n < W.card + K.card) :
    ∃ J ⊆ K, Independent F J ∧ J.Nonempty ∧
      ∃ I ⊆ W \ J.biUnion P, Independent E I ∧ a < I.card + J.card := by
  classical
  by_contra hnone
  have hcap : RankLE (graft E F P) (W.disjSum K) a := by
    intro T hT hi
    by_contra hbig
    let L := T.toLeft
    let J := T.toRight
    have hL : L ⊆ W := by
      intro x hx
      have hx' : Sum.inl x ∈ T := Finset.mem_toLeft.mp hx
      simpa using hT hx'
    have hJ : J ⊆ K := by
      intro p hp
      have hp' : Sum.inr p ∈ T := Finset.mem_toRight.mp hp
      simpa using hT hp'
    have hiL : Independent E L := by
      intro x hx y hy
      exact hi (Sum.inl x) (Finset.mem_toLeft.mp hx)
        (Sum.inl y) (Finset.mem_toLeft.mp hy)
    have hiJ : Independent F J := by
      intro p hp q hq
      exact hi (Sum.inr p) (Finset.mem_toRight.mp hp)
        (Sum.inr q) (Finset.mem_toRight.mp hq)
    have hsum : L.card + J.card = T.card :=
      Finset.card_toLeft_add_card_toRight
    have hn : J.Nonempty := by
      by_contra hz
      have he : J = ∅ := Finset.not_nonempty_iff_eq_empty.mp hz
      have hc : J.card = 0 := by rw [he, Finset.card_empty]
      have hb := hW L hL hiL
      omega
    have hav : L ⊆ W \ J.biUnion P := by
      intro x hx
      refine Finset.mem_sdiff.mpr ⟨hL hx, ?_⟩
      intro hxU
      obtain ⟨p, hp, hxP⟩ := Finset.mem_biUnion.mp hxU
      exact hi (Sum.inl x) (Finset.mem_toLeft.mp hx)
        (Sum.inr p) (Finset.mem_toRight.mp hp) hxP
    exact hnone ⟨J, hJ, hiJ, hn, L, hav, hiL, by omega⟩
  have hb := horder (graft E F P) (W.disjSum K)
    (graft_triangleFree E F P hE hF hP hdisj) hcap
  rw [Finset.card_disjSum] at hb
  omega


/-- If pairwise disjoint neighborhoods have individual deficit at least d,
every triangle-free gadget exceeding the order budget forces a jointly
avoidable union of more than d and at most t of those neighborhoods.
The neighborhood labels need not be injective if edge-disjointness is
verified directly. -/
theorem small_bad_union (E : V → V → Prop) (F : U → U → Prop)
    (P : U → Finset V) (W : Finset V) (K : Finset U) (a n d t : ℕ)
    (hda : d ≤ a) (hE : TriangleFree E) (hF : TriangleFree F)
    (hP : ∀ p, Independent E (P p))
    (hdisj : ∀ p q, F p q → Disjoint (P p) (P q))
    (hW : RankLE E W a) (hK : RankLE F K t)
    (hblock : ∀ p ∈ K, RankLE E (W \ P p) (a-d))
    (horder : ∀ (R : V ⊕ U → V ⊕ U → Prop) (T : Finset (V ⊕ U)),
      TriangleFree R → RankLE R T a → T.card ≤ n)
    (hsize : n < W.card + K.card) :
    ∃ J ⊆ K, Independent F J ∧ d < J.card ∧ J.card ≤ t ∧
      ∃ I ⊆ W \ J.biUnion P, Independent E I ∧ a < I.card + J.card := by
  classical
  obtain ⟨J, hJK, hiJ, hn, I, hI, hiI, hsum⟩ :=
    oversized_graft_witness E F P W K a n hE hF hP hdisj hW horder hsize
  obtain ⟨p, hp⟩ := hn
  have hc := hblock p (hJK hp) I (avoid_member W I J P hI hp) hiI
  exact ⟨J, hJK, hiJ, by omega, hK J hJK hiJ, I, hI, hiI, hsum⟩

def colorJoin (c : U → Bool) (p q : U) : Prop := c p ≠ c q

theorem colorJoin_triangleFree (c : U → Bool) : TriangleFree (colorJoin c) := by
  constructor
  · intro p q h
    exact Ne.symm h
  · intro p h
    exact h rfl
  · intro p q r hp hq hr
    unfold colorJoin at hp hq hr
    cases h1 : c p <;> cases h2 : c q <;> cases h3 : c r <;>
      simp_all


variable {X : Type*} [DecidableEq X]

/-- A pool of labels is rank-feasible when each subpool and every independent
old set avoiding its union fit in the rank cap. -/
def FeasiblePool (E : V → V → Prop) (W : Finset V) (a : ℕ)
    (P : U → Finset V) (J : Finset U) : Prop :=
  ∀ L ⊆ J, ∀ I ⊆ W \ L.biUnion P, Independent E I → I.card + L.card ≤ a

/-- The rank envelope localizes to a proposed pool once a disjoint feasible
reserve pool is retained on the opposite side of a complete join.
An oversized left pool forces an actual bad union on the LEFT, not the
reserve. Restrict the label types to the selected pools to use the
all-label cross-disjointness hypothesis. -/
theorem localized_bad_union (E : V → V → Prop) (W : Finset V) (a n : ℕ)
    (P : U → Finset V) (J : Finset U) (Q : X → Finset V) (T : Finset X)
    (hE : TriangleFree E) (hW : RankLE E W a)
    (hP : ∀ p, Independent E (P p)) (hQ : ∀ q, Independent E (Q q))
    (hcross : ∀ p q, Disjoint (P p) (Q q))
    (hreserve : FeasiblePool E W a Q T)
    (horder : ∀ (R : V ⊕ (U ⊕ X) → V ⊕ (U ⊕ X) → Prop)
      (B : Finset (V ⊕ (U ⊕ X))), TriangleFree R → RankLE R B a → B.card ≤ n)
    (hsize : n < W.card + J.card + T.card) :
    ∃ L ⊆ J, L.Nonempty ∧
      ∃ I ⊆ W \ L.biUnion P, Independent E I ∧ a < I.card + L.card := by
  classical
  let K := J.disjSum T
  let B : U ⊕ X → Finset V := Sum.elim P Q
  let c : U ⊕ X → Bool := Sum.elim (fun _ => false) (fun _ => true)
  have hB : ∀ p, Independent E (B p) := by
    intro p
    rcases p with p | p
    · exact hP p
    · exact hQ p
  have hd : ∀ p q, colorJoin c p q → Disjoint (B p) (B q) := by
    intro p q h
    rcases p with p | p <;> rcases q with q | q
    · exact False.elim (h rfl)
    · exact hcross p q
    · exact (hcross q p).symm
    · exact False.elim (h rfl)
  have hs : n < W.card + K.card := by
    dsimp [K]
    rw [Finset.card_disjSum]
    omega
  obtain ⟨D, hDK, hiD, hnD, I, hI, hiI, hsum⟩ :=
    oversized_graft_witness E (colorJoin c) B W K a n hE
      (colorJoin_triangleFree c) hB hd hW horder hs
  let L := D.toLeft
  let R := D.toRight
  have hL : L ⊆ J := by
    intro p hp
    have h := hDK (Finset.mem_toLeft.mp hp)
    simpa [K] using h
  have hR : R ⊆ T := by
    intro p hp
    have h := hDK (Finset.mem_toRight.mp hp)
    simpa [K] using h
  have hcard : L.card + R.card = D.card :=
    Finset.card_toLeft_add_card_toRight
  have havL : I ⊆ W \ L.biUnion P := by
    intro x hx
    obtain ⟨hw, hnot⟩ := Finset.mem_sdiff.mp (hI hx)
    refine Finset.mem_sdiff.mpr ⟨hw, ?_⟩
    intro hxU
    obtain ⟨p, hp, hxP⟩ := Finset.mem_biUnion.mp hxU
    apply hnot
    exact Finset.mem_biUnion.mpr ⟨Sum.inl p, Finset.mem_toLeft.mp hp, hxP⟩
  have havR : I ⊆ W \ R.biUnion Q := by
    intro x hx
    obtain ⟨hw, hnot⟩ := Finset.mem_sdiff.mp (hI hx)
    refine Finset.mem_sdiff.mpr ⟨hw, ?_⟩
    intro hxU
    obtain ⟨p, hp, hxP⟩ := Finset.mem_biUnion.mp hxU
    apply hnot
    exact Finset.mem_biUnion.mpr ⟨Sum.inr p, Finset.mem_toRight.mp hp, hxP⟩
  have hzR : R = ∅ := by
    by_contra hne
    have hnR : R.Nonempty := Finset.nonempty_iff_ne_empty.mpr hne
    obtain ⟨q, hq⟩ := hnR
    have hzL : L = ∅ := by
      by_contra hneL
      obtain ⟨p, hp⟩ := Finset.nonempty_iff_ne_empty.mpr hneL
      have hc : colorJoin c (Sum.inl p) (Sum.inr q) := by
        simp [colorJoin, c]
      exact hiD _ (Finset.mem_toLeft.mp hp) _ (Finset.mem_toRight.mp hq) hc
    have hcL : L.card = 0 := by simp [hzL]
    have hb := hreserve R hR I havR hiI
    omega
  have hcR : R.card = 0 := by simp [hzR]
  have hcD : 0 < D.card := Finset.card_pos.mpr hnD
  have hnL : L.Nonempty := Finset.card_pos.mp (by omega)
  exact ⟨L, hL, hnL, I, havL, hiI, by omega⟩

/-- Any feasible pool must fit in the budget left after a disjoint feasible
reserve. This is the local Hall capacity inequality. -/
theorem localized_pool_bound (E : V → V → Prop) (W : Finset V) (a n : ℕ)
    (P : U → Finset V) (J : Finset U) (Q : X → Finset V) (T : Finset X)
    (hE : TriangleFree E) (hW : RankLE E W a)
    (hP : ∀ p, Independent E (P p)) (hQ : ∀ q, Independent E (Q q))
    (hcross : ∀ p q, Disjoint (P p) (Q q))
    (hpool : FeasiblePool E W a P J) (hreserve : FeasiblePool E W a Q T)
    (horder : ∀ (R : V ⊕ (U ⊕ X) → V ⊕ (U ⊕ X) → Prop)
      (B : Finset (V ⊕ (U ⊕ X))), TriangleFree R → RankLE R B a → B.card ≤ n) :
    W.card + J.card + T.card ≤ n := by
  by_contra h
  obtain ⟨L, hL, _, I, hI, hiI, hsum⟩ :=
    localized_bad_union E W a n P J Q T hE hW hP hQ hcross hreserve horder
      (by omega)
  have hb := hpool L hL I hI hiI
  omega

/-- With a local budget r, r+1 full-local-deficit labels have a
common old avoiding independent set of size exactly a-r, even if the
original puncture is much larger. The reserve is never used in a
violating independent set. Repeated labels are permitted. -/
theorem localized_full_deficit (E : V → V → Prop) (W : Finset V) (a n r : ℕ)
    (P : U → Finset V) (J : Finset U) (Q : X → Finset V) (T : Finset X)
    (hra : r ≤ a) (hJ : J.card = r+1)
    (hE : TriangleFree E) (hW : RankLE E W a)
    (hP : ∀ p, Independent E (P p)) (hQ : ∀ q, Independent E (Q q))
    (hcross : ∀ p q, Disjoint (P p) (Q q))
    (hreserve : FeasiblePool E W a Q T)
    (hblock : ∀ p ∈ J, RankLE E (W \ P p) (a-r))
    (horder : ∀ (R : V ⊕ (U ⊕ X) → V ⊕ (U ⊕ X) → Prop)
      (B : Finset (V ⊕ (U ⊕ X))), TriangleFree R → RankLE R B a → B.card ≤ n)
    (hsize : n < W.card + J.card + T.card) :
    ∃ I ⊆ W \ J.biUnion P, Independent E I ∧ I.card = a-r := by
  classical
  obtain ⟨L, hL, hn, I, hI, hiI, hsum⟩ :=
    localized_bad_union E W a n P J Q T hE hW hP hQ hcross hreserve horder hsize
  obtain ⟨p, hp⟩ := hn
  have hc := hblock p (hL hp) I (avoid_member W I L P hI hp) hiI
  have hle := Finset.card_le_card hL
  have heq : L = J := Finset.eq_of_subset_of_card_le hL (by omega)
  subst L
  exact ⟨I, hI, hiI, by omega⟩


variable {Y : Type*} [DecidableEq Y]

/-- Quantitative reserve-side avoidance. Append new twins with old
neighborhood A to the reserve side of a complete join. If the enlarged
graft exceeds the envelope, a violating set must select new twins and
possibly some original reserve vertices, but cannot select the feasible
opposite pool. Its old and original-reserve parts jointly avoid A.
The number of new twins is the available slack plus one. -/
theorem reserve_side_avoidance (E : V → V → Prop) (W : Finset V) (a n : ℕ)
    (P : U → Finset V) (J : Finset U) (Q : X → Finset V) (T : Finset X)
    (A : Finset V) (M : Finset Y)
    (hE : TriangleFree E) (hW : RankLE E W a)
    (hP : ∀ p, Independent E (P p)) (hQ : ∀ q, Independent E (Q q))
    (hA : Independent E A)
    (hcross : ∀ p q, Disjoint (P p) (Q q))
    (hcrossA : ∀ p, Disjoint (P p) A)
    (hpool : FeasiblePool E W a P J) (hreserve : FeasiblePool E W a Q T)
    (horder : ∀ (R : V ⊕ ((X ⊕ Y) ⊕ U) → V ⊕ ((X ⊕ Y) ⊕ U) → Prop)
      (B : Finset (V ⊕ ((X ⊕ Y) ⊕ U))),
      TriangleFree R → RankLE R B a → B.card ≤ n)
    (hsize : n < W.card + J.card + T.card + M.card) :
    ∃ B ⊆ T, ∃ I ⊆ W \ (A ∪ B.biUnion Q),
      Independent E I ∧ a < I.card + B.card + M.card := by
  classical
  let K := T.disjSum M
  let Q' : X ⊕ Y → Finset V := Sum.elim Q (fun _ => A)
  have hQ' : ∀ x, Independent E (Q' x) := by
    intro x
    rcases x with x | y
    · exact hQ x
    · exact hA
  have hd : ∀ x p, Disjoint (Q' x) (P p) := by
    intro x p
    rcases x with x | y
    · exact (hcross p x).symm
    · exact (hcrossA p).symm
  have hs : n < W.card + K.card + J.card := by
    dsimp [K]
    rw [Finset.card_disjSum]
    omega
  obtain ⟨D, hDK, hnD, I, hI, hiI, hsum⟩ :=
    localized_bad_union E W a n Q' K P J hE hW hQ' hP hd hpool horder hs
  let B := D.toLeft
  let R := D.toRight
  have hB : B ⊆ T := by
    intro q hq
    have h := hDK (Finset.mem_toLeft.mp hq)
    simpa [K] using h
  have hR : R ⊆ M := by
    intro q hq
    have h := hDK (Finset.mem_toRight.mp hq)
    simpa [K] using h
  have hcard : B.card + R.card = D.card :=
    Finset.card_toLeft_add_card_toRight
  have havB : I ⊆ W \ B.biUnion Q := by
    intro x hx
    obtain ⟨hw, hnot⟩ := Finset.mem_sdiff.mp (hI hx)
    refine Finset.mem_sdiff.mpr ⟨hw, ?_⟩
    intro hxU
    obtain ⟨p, hp, hxP⟩ := Finset.mem_biUnion.mp hxU
    apply hnot
    exact Finset.mem_biUnion.mpr ⟨Sum.inl p, Finset.mem_toLeft.mp hp, hxP⟩
  have hnR : R.Nonempty := by
    by_contra hn
    have he : R = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
    have hz : R.card = 0 := by simp [he]
    have hb := hreserve B hB I havB hiI
    omega
  obtain ⟨p, hp⟩ := hnR
  have hav : I ⊆ W \ (A ∪ B.biUnion Q) := by
    intro x hx
    obtain ⟨hw, hnot⟩ := Finset.mem_sdiff.mp (hI hx)
    refine Finset.mem_sdiff.mpr ⟨hw, ?_⟩
    intro hU
    rcases Finset.mem_union.mp hU with hxA | hxB
    · exact hnot (Finset.mem_biUnion.mpr
        ⟨Sum.inr p, Finset.mem_toRight.mp hp, hxA⟩)
    · exact (Finset.mem_sdiff.mp (havB hx)).2 hxB
  have hle := Finset.card_le_card hR
  exact ⟨B, hB, I, hav, hiI, by omega⟩

end Erdos165.LocalizedPuncturePools

#print axioms Erdos165.LocalizedPuncturePools.localized_bad_union
#print axioms Erdos165.LocalizedPuncturePools.localized_pool_bound
#print axioms Erdos165.LocalizedPuncturePools.localized_full_deficit

#print axioms Erdos165.LocalizedPuncturePools.reserve_side_avoidance
