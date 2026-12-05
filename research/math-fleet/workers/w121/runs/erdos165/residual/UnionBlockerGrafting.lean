import Mathlib.Data.Finset.Sum
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic

namespace Erdos165.UnionBlockerGrafting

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

theorem empty_triangleFree : TriangleFree (fun _ _ : U => False) := by
  constructor
  · intro u v h
    exact h
  · intro u h
    exact h
  · intro u v w h _ _
    exact h

/-- An oversized edgeless gadget with z+1 vertices and z-deficit
neighborhoods forces one old independent set of size exactly a-z
avoiding ALL the neighborhoods. Repetitions of a neighborhood are
allowed, so the result applies to any nonempty family of at most z+1
such neighborhoods. -/
theorem strongest_blockers_joint_avoidance (E : V → V → Prop)
    (P : U → Finset V) (W : Finset V) (K : Finset U) (a z : ℕ)
    (hza : z ≤ a) (hK : K.card = z+1)
    (hE : TriangleFree E) (hP : ∀ p, Independent E (P p))
    (hW : RankLE E W a)
    (hblock : ∀ p ∈ K, RankLE E (W \ P p) (a-z))
    (horder : ∀ (R : V ⊕ U → V ⊕ U → Prop) (T : Finset (V ⊕ U)),
      TriangleFree R → RankLE R T a → T.card ≤ W.card+z) :
    ∃ I ⊆ W \ K.biUnion P, Independent E I ∧ I.card = a-z := by
  classical
  have hsize : W.card+z < W.card+K.card := by omega
  obtain ⟨J, hJK, _, hn, I, hI, hi, hsum⟩ :=
    oversized_graft_witness E (fun _ _ : U => False) P W K a (W.card+z)
      hE empty_triangleFree hP (fun _ _ h => False.elim h) hW horder hsize
  obtain ⟨p, hp⟩ := hn
  have hc := hblock p (hJK hp) I (avoid_member W I J P hI hp) hi
  have hle := Finset.card_le_card hJK
  have heq : J = K := Finset.eq_of_subset_of_card_le hJK (by omega)
  rw [heq] at hI
  exact ⟨I, hI, hi, by omega⟩

/-- Two independent neighborhoods, not necessarily disjoint, support
r and s independent clones provided their separate and JOINT rank
caps hold. The conclusion is the exact order bound for this graft. -/
theorem two_blocker_union_bound (E : V → V → Prop) (W A B : Finset V)
    (a n r s : ℕ) (hrs : r+s ≤ a)
    (hE : TriangleFree E) (hA : Independent E A) (hB : Independent E B)
    (hW : RankLE E W a)
    (hcapA : RankLE E (W \ A) (a-r))
    (hcapB : RankLE E (W \ B) (a-s))
    (hcapAB : RankLE E (W \ (A ∪ B)) (a-(r+s)))
    (horder : ∀ (R : V ⊕ (Fin r ⊕ Fin s) → V ⊕ (Fin r ⊕ Fin s) → Prop)
      (T : Finset (V ⊕ (Fin r ⊕ Fin s))),
      TriangleFree R → RankLE R T a → T.card ≤ n) :
    W.card + r+s ≤ n := by
  classical
  by_contra hlarge
  let P : Fin r ⊕ Fin s → Finset V := Sum.elim (fun _ => A) (fun _ => B)
  let K : Finset (Fin r ⊕ Fin s) := Finset.univ
  have hP : ∀ p, Independent E (P p) := by
    intro p
    rcases p with p | p
    · exact hA
    · exact hB
  have hcard : K.card = r+s := by simp [K]
  have hsize : n < W.card + K.card := by omega
  obtain ⟨J, _, _, hn, I, hI, hi, hsum⟩ :=
    oversized_graft_witness E (fun _ _ : Fin r ⊕ Fin s => False)
      P W K a n hE empty_triangleFree hP (fun _ _ h => False.elim h) hW horder hsize
  have hparts : J.toLeft.card + J.toRight.card = J.card :=
    Finset.card_toLeft_add_card_toRight
  have hl : J.toLeft.card ≤ r := by
    simpa using Finset.card_le_card (Finset.subset_univ J.toLeft)
  have hr : J.toRight.card ≤ s := by
    simpa using Finset.card_le_card (Finset.subset_univ J.toRight)
  have havA : J.toLeft.Nonempty → I ⊆ W \ A := by
    rintro ⟨p, hp⟩
    exact avoid_member W I J P hI (Finset.mem_toLeft.mp hp)
  have havB : J.toRight.Nonempty → I ⊆ W \ B := by
    rintro ⟨p, hp⟩
    exact avoid_member W I J P hI (Finset.mem_toRight.mp hp)
  by_cases hL : J.toLeft.Nonempty
  · by_cases hR : J.toRight.Nonempty
    · have hIA := havA hL
      have hIB := havB hR
      have hIAB : I ⊆ W \ (A ∪ B) := by
        intro x hx
        obtain ⟨hw, ha⟩ := Finset.mem_sdiff.mp (hIA hx)
        obtain ⟨_, hb⟩ := Finset.mem_sdiff.mp (hIB hx)
        refine Finset.mem_sdiff.mpr ⟨hw, ?_⟩
        intro hu
        rcases Finset.mem_union.mp hu with h | h
        · exact ha h
        · exact hb h
      have hc := hcapAB I hIAB hi
      omega
    · have hz : J.toRight.card = 0 := by
        rw [Finset.not_nonempty_iff_eq_empty.mp hR, Finset.card_empty]
      have hc := hcapA I (havA hL) hi
      omega
  · have hz : J.toLeft.card = 0 := by
      rw [Finset.not_nonempty_iff_eq_empty.mp hL, Finset.card_empty]
    have hR : J.toRight.Nonempty := by
      by_contra h
      have hz' : J.toRight.card = 0 := by
        rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.card_empty]
      have hpos := Finset.card_pos.mpr hn
      omega
    have hc := hcapB I (havB hR) hi
    omega

end Erdos165.UnionBlockerGrafting

#print axioms Erdos165.UnionBlockerGrafting.graft_triangleFree
#print axioms Erdos165.UnionBlockerGrafting.avoid_member
#print axioms Erdos165.UnionBlockerGrafting.oversized_graft_witness
#print axioms Erdos165.UnionBlockerGrafting.strongest_blockers_joint_avoidance
#print axioms Erdos165.UnionBlockerGrafting.two_blocker_union_bound
