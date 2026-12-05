import Mathlib.Data.Finset.Sum
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic

namespace Erdos165.RankExtremalGrafting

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

/-- A single sufficiently large deficit among the selected gadget vertices
bounds the old part. No independence-rank computation is hidden in the proof:
the deficit profile and residual rank caps are explicit hypotheses. -/
theorem graft_rank (E : V → V → Prop) (F : U → U → Prop)
    (P : U → Finset V) (W : Finset V) (K : Finset U)
    (a : ℕ) (d : U → ℕ) (hW : RankLE E W a)
    (hd : ∀ p ∈ K, d p ≤ a)
    (hblock : ∀ p ∈ K, RankLE E (W \ P p) (a - d p))
    (hprofile : ∀ J ⊆ K, Independent F J → J.Nonempty →
      ∃ p ∈ J, J.card ≤ d p) :
    RankLE (graft E F P) (W.disjSum K) a := by
  classical
  intro I hI hi
  let L := I.toLeft
  let J := I.toRight
  have hL : L ⊆ W := by
    intro x hx
    have hx' : Sum.inl x ∈ I := Finset.mem_toLeft.mp hx
    simpa using hI hx'
  have hJ : J ⊆ K := by
    intro p hp
    have hp' : Sum.inr p ∈ I := Finset.mem_toRight.mp hp
    simpa using hI hp'
  have hiL : Independent E L := by
    intro x hx y hy
    exact hi (Sum.inl x) (Finset.mem_toLeft.mp hx)
      (Sum.inl y) (Finset.mem_toLeft.mp hy)
  have hiJ : Independent F J := by
    intro p hp q hq
    exact hi (Sum.inr p) (Finset.mem_toRight.mp hp)
      (Sum.inr q) (Finset.mem_toRight.mp hq)
  have hsum : L.card + J.card = I.card :=
    Finset.card_toLeft_add_card_toRight
  by_cases hn : J.Nonempty
  · obtain ⟨p, hp, hsize⟩ := hprofile J hJ hiJ hn
    have hav : L ⊆ W \ P p := by
      intro x hx
      refine Finset.mem_sdiff.mpr ⟨hL hx, ?_⟩
      exact hi (Sum.inl x) (Finset.mem_toLeft.mp hx)
        (Sum.inr p) (Finset.mem_toRight.mp hp)
    have hl := hblock p (hJ hp) L hav hiL
    have hp' := hd p (hJ hp)
    omega
  · have he : J = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
    have hz : J.card = 0 := by rw [he, Finset.card_empty]
    have hl := hW L hL hiL
    omega

/-- An order envelope on the sum type bounds the size of every valid graft. -/
theorem graft_order_bound (E : V → V → Prop) (F : U → U → Prop)
    (P : U → Finset V) (W : Finset V) (K : Finset U)
    (a n : ℕ) (d : U → ℕ)
    (hE : TriangleFree E) (hF : TriangleFree F)
    (hP : ∀ p, Independent E (P p))
    (hdisj : ∀ p q, F p q → Disjoint (P p) (P q))
    (hW : RankLE E W a) (hd : ∀ p ∈ K, d p ≤ a)
    (hblock : ∀ p ∈ K, RankLE E (W \ P p) (a - d p))
    (hprofile : ∀ J ⊆ K, Independent F J → J.Nonempty →
      ∃ p ∈ J, J.card ≤ d p)
    (horder : ∀ (R : V ⊕ U → V ⊕ U → Prop) (T : Finset (V ⊕ U)),
      TriangleFree R → RankLE R T a → T.card ≤ n) :
    W.card + K.card ≤ n := by
  have h := horder (graft E F P) (W.disjSum K)
    (graft_triangleFree E F P hE hF hP hdisj)
    (graft_rank E F P W K a d hW hd hblock hprofile)
  simpa only [Finset.card_disjSum] using h

/-- Uniform independent blockers of deficit d can host any triangle-free
gadget of rank at most d, subject to the disjointness condition. -/
theorem uniform_blocker_graft (E : V → V → Prop) (F : U → U → Prop)
    (P : U → Finset V) (W : Finset V) (K : Finset U)
    (a n d : ℕ) (hda : d ≤ a)
    (hE : TriangleFree E) (hF : TriangleFree F)
    (hP : ∀ p, Independent E (P p))
    (hdisj : ∀ p q, F p q → Disjoint (P p) (P q))
    (hW : RankLE E W a) (hK : RankLE F K d)
    (hblock : ∀ p ∈ K, RankLE E (W \ P p) (a - d))
    (horder : ∀ (R : V ⊕ U → V ⊕ U → Prop) (T : Finset (V ⊕ U)),
      TriangleFree R → RankLE R T a → T.card ≤ n) :
    W.card + K.card ≤ n := by
  apply graft_order_bound E F P W K a n (fun _ => d)
    hE hF hP hdisj hW (fun _ _ => hda) hblock _ horder
  intro J hJ hi hn
  obtain ⟨p, hp⟩ := hn
  exact ⟨p, hp, hK J hJ hi⟩

def completeBipartite (r s : ℕ) :
    Fin r ⊕ Fin s → Fin r ⊕ Fin s → Prop
  | .inl _, .inl _ => False
  | .inl _, .inr _ => True
  | .inr _, .inl _ => True
  | .inr _, .inr _ => False

theorem completeBipartite_triangleFree (r s : ℕ) :
    TriangleFree (completeBipartite r s) := by
  constructor
  · intro x y
    rcases x with x | x <;> rcases y with y | y <;> simp [completeBipartite]
  · intro x
    rcases x with x | x <;> simp [completeBipartite]
  · intro x y z hxy hyz hzx
    rcases x with x | x <;> rcases y with y | y <;> rcases z with z | z <;>
      simp [completeBipartite] at *

/-- A nonempty independent gadget set lies entirely on one side and its
cardinality is bounded by the capacity assigned to that side. -/
theorem bipartite_profile (r s : ℕ) (J : Finset (Fin r ⊕ Fin s))
    (hi : Independent (completeBipartite r s) J) (hn : J.Nonempty) :
    ∃ p ∈ J, J.card ≤ Sum.elim (fun _ : Fin r => r) (fun _ : Fin s => s) p := by
  classical
  have hsum : J.toLeft.card + J.toRight.card = J.card :=
    Finset.card_toLeft_add_card_toRight
  obtain ⟨p, hp⟩ := hn
  rcases p with p | p
  · have he : J.toRight = ∅ := by
      ext q
      simp only [Finset.mem_empty, iff_false]
      intro hq
      exact hi (Sum.inl p) hp (Sum.inr q) (Finset.mem_toRight.mp hq) True.intro
    have hL : J.toLeft.card ≤ r := by
      simpa using Finset.card_le_card (Finset.subset_univ J.toLeft)
    rw [he, Finset.card_empty] at hsum
    exact ⟨Sum.inl p, hp, by change J.card ≤ r; omega⟩
  · have he : J.toLeft = ∅ := by
      ext q
      simp only [Finset.mem_empty, iff_false]
      intro hq
      exact hi (Sum.inr p) hp (Sum.inl q) (Finset.mem_toLeft.mp hq) True.intro
    have hR : J.toRight.card ≤ s := by
      simpa using Finset.card_le_card (Finset.subset_univ J.toRight)
    rw [he, Finset.card_empty] at hsum
    exact ⟨Sum.inr p, hp, by change J.card ≤ s; omega⟩

/-- Unequal disjoint independent blockers of losses r and s admit a graft
with exactly r+s vertices. The envelope may be the exact Ramsey order M(a). -/
theorem two_blocker_graft (E : V → V → Prop) (W A B : Finset V)
    (a n r s : ℕ) (hr : r ≤ a) (hs : s ≤ a)
    (hE : TriangleFree E) (hA : Independent E A) (hB : Independent E B)
    (hAB : Disjoint A B) (hW : RankLE E W a)
    (hcapA : RankLE E (W \ A) (a-r))
    (hcapB : RankLE E (W \ B) (a-s))
    (horder : ∀ (R : V ⊕ (Fin r ⊕ Fin s) → V ⊕ (Fin r ⊕ Fin s) → Prop)
      (T : Finset (V ⊕ (Fin r ⊕ Fin s))),
      TriangleFree R → RankLE R T a → T.card ≤ n) :
    W.card + r + s ≤ n := by
  classical
  let P : Fin r ⊕ Fin s → Finset V := Sum.elim (fun _ => A) (fun _ => B)
  let d : Fin r ⊕ Fin s → ℕ := Sum.elim (fun _ => r) (fun _ => s)
  have hp : ∀ p, Independent E (P p) := by
    intro p
    rcases p with p | p
    · exact hA
    · exact hB
  have hdisj : ∀ p q, completeBipartite r s p q → Disjoint (P p) (P q) := by
    intro p q h
    rcases p with p | p <;> rcases q with q | q
    · exact False.elim h
    · exact hAB
    · exact hAB.symm
    · exact False.elim h
  have hd : ∀ p ∈ (Finset.univ : Finset (Fin r ⊕ Fin s)), d p ≤ a := by
    intro p _
    rcases p with p | p
    · exact hr
    · exact hs
  have hb : ∀ p ∈ (Finset.univ : Finset (Fin r ⊕ Fin s)),
      RankLE E (W \ P p) (a - d p) := by
    intro p _
    rcases p with p | p
    · exact hcapA
    · exact hcapB
  have hprofile : ∀ J ⊆ (Finset.univ : Finset (Fin r ⊕ Fin s)),
      Independent (completeBipartite r s) J → J.Nonempty →
      ∃ p ∈ J, J.card ≤ d p := by
    intro J _ hi hn
    exact bipartite_profile r s J hi hn
  have h := graft_order_bound E (completeBipartite r s) P W Finset.univ
    a n d hE (completeBipartite_triangleFree r s) hp hdisj hW hd hb hprofile horder
  have hcard : (Finset.univ : Finset (Fin r ⊕ Fin s)).card = r+s := by simp
  rw [hcard] at h
  omega

end Erdos165.RankExtremalGrafting

#print axioms Erdos165.RankExtremalGrafting.graft_triangleFree
#print axioms Erdos165.RankExtremalGrafting.graft_rank
#print axioms Erdos165.RankExtremalGrafting.graft_order_bound
#print axioms Erdos165.RankExtremalGrafting.uniform_blocker_graft
#print axioms Erdos165.RankExtremalGrafting.two_blocker_graft
