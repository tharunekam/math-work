import Mathlib.Data.Finset.Sum
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic

namespace Erdos165.AugmentedPuncture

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



variable {Y : Type*} [DecidableEq Y]

/-- Add mutually nonadjacent twins, adjacent on the gadget side to the
same independent reserve R. The old-side neighborhood of every twin is A. -/
def augment (F : U → U → Prop) (R : Finset U) : U ⊕ Y → U ⊕ Y → Prop
  | .inl p, .inl q => F p q
  | .inl p, .inr _ => p ∈ R
  | .inr _, .inl p => p ∈ R
  | .inr _, .inr _ => False

theorem augment_triangleFree (F : U → U → Prop) (R : Finset U)
    (hF : TriangleFree F) (hR : Independent F R) :
    TriangleFree (augment (Y := Y) F R) := by
  constructor
  · intro x y h
    rcases x with x | x <;> rcases y with y | y
    · exact hF.symm _ _ h
    · exact h
    · exact h
    · exact h
  · intro x
    rcases x with x | x
    · exact hF.irrefl x
    · exact id
  · intro x y z hxy hyz hzx
    rcases x with x | x <;> rcases y with y | y <;> rcases z with z | z
    · exact hF.noTriangle _ _ _ hxy hyz hzx
    · exact hR x hzx y hyz hxy
    · exact hR z hyz x hxy hzx
    · exact hyz
    · exact hR y hxy z hzx hyz
    · exact hzx
    · exact hxy
    · exact hxy

/-- The augmented-puncture witness. The original pool is feasible even
without its added edges F. If the twins overshoot the order envelope,
a violating independent set uses a twin, and the remaining gadget part
lies outside the reserve and is independent for F. Its old part avoids A
and all chosen gadget neighborhoods. -/
theorem augmented_puncture_witness
    (E : V → V → Prop) (F : U → U → Prop)
    (W : Finset V) (Z R : Finset U) (M : Finset Y)
    (P : U → Finset V) (A : Finset V) (a n : ℕ)
    (hE : TriangleFree E) (hF : TriangleFree F)
    (hW : RankLE E W a)
    (hP : ∀ p, Independent E (P p))
    (hA : Independent E A)
    (hR : Independent F R)
    (hdisj : ∀ p q, F p q → Disjoint (P p) (P q))
    (hcross : ∀ p ∈ R, Disjoint (P p) A)
    (hpool : ∀ J ⊆ Z, ∀ I ⊆ W \ J.biUnion P,
      Independent E I → I.card + J.card ≤ a)
    (horder : ∀ (B : V ⊕ (U ⊕ Y) → V ⊕ (U ⊕ Y) → Prop)
      (T : Finset (V ⊕ (U ⊕ Y))), TriangleFree B → RankLE B T a → T.card ≤ n)
    (hsize : n < W.card + Z.card + M.card) :
    ∃ J ⊆ Z \ R, Independent F J ∧
      ∃ I ⊆ W \ (A ∪ J.biUnion P), Independent E I ∧
        a < I.card + J.card + M.card := by
  classical
  let K := Z.disjSum M
  let Q : U ⊕ Y → Finset V := Sum.elim P (fun _ => A)
  have hQ : ∀ p, Independent E (Q p) := by
    intro p
    rcases p with p | p
    · exact hP p
    · exact hA
  have hd : ∀ p q, augment F R p q → Disjoint (Q p) (Q q) := by
    intro p q h
    rcases p with p | p <;> rcases q with q | q
    · exact hdisj p q h
    · exact hcross p h
    · exact (hcross q h).symm
    · exact False.elim h
  have hs : n < W.card + K.card := by
    dsimp [K]
    rw [Finset.card_disjSum]
    omega
  obtain ⟨D, hDK, hiD, hnD, I, hI, hiI, hsum⟩ :=
    oversized_graft_witness E (augment F R) Q W K a n hE
      (augment_triangleFree F R hF hR) hQ hd hW horder hs
  let J := D.toLeft
  let L := D.toRight
  have hJ : J ⊆ Z := by
    intro p hp
    have h := hDK (Finset.mem_toLeft.mp hp)
    simpa [K] using h
  have hL : L ⊆ M := by
    intro p hp
    have h := hDK (Finset.mem_toRight.mp hp)
    simpa [K] using h
  have hc : J.card + L.card = D.card :=
    Finset.card_toLeft_add_card_toRight
  have havJ : I ⊆ W \ J.biUnion P := by
    intro x hx
    obtain ⟨hw, hn⟩ := Finset.mem_sdiff.mp (hI hx)
    refine Finset.mem_sdiff.mpr ⟨hw, ?_⟩
    intro hxU
    obtain ⟨p, hp, hxP⟩ := Finset.mem_biUnion.mp hxU
    exact hn (Finset.mem_biUnion.mpr ⟨Sum.inl p, Finset.mem_toLeft.mp hp, hxP⟩)
  have hnL : L.Nonempty := by
    by_contra hn
    have he : L = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
    have hz : L.card = 0 := by simp [he]
    have hb := hpool J hJ I havJ hiI
    omega
  obtain ⟨y, hy⟩ := hnL
  have hJR : J ⊆ Z \ R := by
    intro p hp
    refine Finset.mem_sdiff.mpr ⟨hJ hp, ?_⟩
    intro hpR
    exact hiD _ (Finset.mem_toLeft.mp hp) _ (Finset.mem_toRight.mp hy) hpR
  have hiJ : Independent F J := by
    intro p hp q hq h
    exact hiD _ (Finset.mem_toLeft.mp hp) _ (Finset.mem_toLeft.mp hq) h
  have hav : I ⊆ W \ (A ∪ J.biUnion P) := by
    intro x hx
    obtain ⟨hw, hn⟩ := Finset.mem_sdiff.mp (hI hx)
    refine Finset.mem_sdiff.mpr ⟨hw, ?_⟩
    intro hxU
    rcases Finset.mem_union.mp hxU with hxA | hxJ
    · exact hn (Finset.mem_biUnion.mpr ⟨Sum.inr y, Finset.mem_toRight.mp hy, hxA⟩)
    · exact (Finset.mem_sdiff.mp (havJ hx)).2 hxJ
  have hle := Finset.card_le_card hL
  exact ⟨J, hJR, hiJ, I, hav, hiI, by omega⟩

/-- A deficit d of an independent old set is bounded by the rank b of
the available puncture with its added disjointness edges, plus the slack s.
The twins have cardinality s+1. -/
theorem augmented_puncture_rank_bound
    (E : V → V → Prop) (F : U → U → Prop)
    (W : Finset V) (Z R : Finset U) (M : Finset Y)
    (P : U → Finset V) (A : Finset V) (a n d b s : ℕ)
    (hda : d ≤ a) (hM : M.card = s + 1)
    (hE : TriangleFree E) (hF : TriangleFree F)
    (hW : RankLE E W a)
    (hP : ∀ p, Independent E (P p))
    (hA : Independent E A)
    (hR : Independent F R)
    (hdisj : ∀ p q, F p q → Disjoint (P p) (P q))
    (hcross : ∀ p ∈ R, Disjoint (P p) A)
    (hpool : ∀ J ⊆ Z, ∀ I ⊆ W \ J.biUnion P,
      Independent E I → I.card + J.card ≤ a)
    (horder : ∀ (B : V ⊕ (U ⊕ Y) → V ⊕ (U ⊕ Y) → Prop)
      (T : Finset (V ⊕ (U ⊕ Y))), TriangleFree B → RankLE B T a → T.card ≤ n)
    (hsize : n < W.card + Z.card + M.card)
    (hAdef : RankLE E (W \ A) (a-d))
    (hAvail : RankLE F (Z \ R) b) :
    d ≤ s + b := by
  obtain ⟨J, hJ, hiJ, I, hI, hiI, hsum⟩ :=
    augmented_puncture_witness E F W Z R M P A a n hE hF hW hP hA hR
      hdisj hcross hpool horder hsize
  have hiA : I ⊆ W \ A := by
    intro x hx
    obtain ⟨hw, hn⟩ := Finset.mem_sdiff.mp (hI hx)
    exact Finset.mem_sdiff.mpr ⟨hw, fun ha => hn (Finset.mem_union_left _ ha)⟩
  have hIcard := hAdef I hiA hiI
  have hJcard := hAvail J hJ hiJ
  omega

end Erdos165.AugmentedPuncture

#print axioms Erdos165.AugmentedPuncture.augment_triangleFree
#print axioms Erdos165.AugmentedPuncture.augmented_puncture_witness
#print axioms Erdos165.AugmentedPuncture.augmented_puncture_rank_bound
