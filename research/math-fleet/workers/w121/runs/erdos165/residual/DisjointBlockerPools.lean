import Mathlib.Data.Finset.Sum
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic

namespace Erdos165.DisjointBlockerPools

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

/-- Complete joins of two disjoint neighborhood pools: only same-color
subsets can occur in an independent gadget set. Therefore if all
nonempty subsets of each pool have enough union deficit, their TOTAL
number of labels is bounded by the order budget. -/
theorem disjoint_pool_join_bound (E : V → V → Prop)
    (P : U → Finset V) (W : Finset V) (K : Finset U) (c : U → Bool)
    (a n : ℕ) (hE : TriangleFree E) (hP : ∀ p, Independent E (P p))
    (hcross : ∀ p q, c p ≠ c q → Disjoint (P p) (P q))
    (hW : RankLE E W a)
    (hcap : ∀ J ⊆ K, J.Nonempty →
      (∀ p ∈ J, ∀ q ∈ J, c p = c q) →
      J.card ≤ a ∧ RankLE E (W \ J.biUnion P) (a-J.card))
    (horder : ∀ (R : V ⊕ U → V ⊕ U → Prop) (T : Finset (V ⊕ U)),
      TriangleFree R → RankLE R T a → T.card ≤ n) :
    W.card + K.card ≤ n := by
  classical
  by_contra h
  have hs : n < W.card + K.card := by omega
  obtain ⟨J, hJK, hiJ, hn, I, hI, hiI, hsum⟩ :=
    oversized_graft_witness E (colorJoin c) P W K a n hE
      (colorJoin_triangleFree c) hP hcross hW horder hs
  have hm : ∀ p ∈ J, ∀ q ∈ J, c p = c q := by
    intro p hp q hq
    by_contra hneq
    exact hiJ p hp q hq hneq
  obtain ⟨hja, hc⟩ := hcap J hJK hn hm
  have hi := hc I hI hiI
  omega

/-- At budget two, a three-label independent-neighborhood pool with
positive individual deficits and two disjoint cross pairs cannot have
a two-element same-color pool with union deficit at least two.
This is a precise 3-vertex path-graft obstruction, even when the
two endpoint neighborhoods overlap. -/
theorem path_pool_bad_pair (E : V → V → Prop)
    (P : U → Finset V) (W : Finset V) (K : Finset U) (c : U → Bool)
    (a : ℕ) (hK : K.card = 3) (ha : 1 ≤ a)
    (hE : TriangleFree E) (hP : ∀ p, Independent E (P p))
    (hcross : ∀ p q, c p ≠ c q → Disjoint (P p) (P q))
    (hW : RankLE E W a)
    (hblock : ∀ p ∈ K, RankLE E (W \ P p) (a-1))
    (hmono : ∀ J ⊆ K, (∀ p ∈ J, ∀ q ∈ J, c p = c q) → J.card ≤ 2)
    (horder : ∀ (R : V ⊕ U → V ⊕ U → Prop) (T : Finset (V ⊕ U)),
      TriangleFree R → RankLE R T a → T.card ≤ W.card+2) :
    ∃ J ⊆ K, J.card = 2 ∧ (∀ p ∈ J, ∀ q ∈ J, c p = c q) ∧
      ∃ I ⊆ W \ J.biUnion P, Independent E I ∧ I.card = a-1 := by
  classical
  have hsize : W.card+2 < W.card+K.card := by omega
  have hRank : RankLE (colorJoin c) K 2 := by
    intro J hJ hi
    apply hmono J hJ
    intro p hp q hq
    by_contra hneq
    exact hi p hp q hq hneq
  obtain ⟨J, hJK, hiJ, hgt, hle, I, hI, hiI, hsum⟩ :=
    small_bad_union E (colorJoin c) P W K a (W.card+2) 1 2 ha hE
      (colorJoin_triangleFree c) hP hcross hW hRank hblock horder hsize
  have hj : J.card = 2 := by omega
  have hn : J.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨p, hp⟩ := hn
  have hc := hblock p (hJK hp) I (avoid_member W I J P hI hp) hiI
  refine ⟨J, hJK, hj, ?_, I, hI, hiI, by omega⟩
  intro x hx y hy
  by_contra hneq
  exact hiJ x hx y hy hneq

end Erdos165.DisjointBlockerPools

#print axioms Erdos165.DisjointBlockerPools.small_bad_union
#print axioms Erdos165.DisjointBlockerPools.colorJoin_triangleFree
#print axioms Erdos165.DisjointBlockerPools.disjoint_pool_join_bound
#print axioms Erdos165.DisjointBlockerPools.path_pool_bad_pair
