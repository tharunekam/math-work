import Gluing
import OMAReductions.R_mo_364725_R2

/-!
# Completing a complex from its deletion and vertex link

The complexes below use the nonempty-face convention of the registered statement.
The deletion and link completions use the old vertices only. The original
complex embeds into their union after the distinguished vertex is coned over
the completed link. The integral homology argument uses W01's verified gluing
lemma and the canonical R2 cone contraction.
-/

namespace W112.Vertex

open OMA.S_mo_364725
open W01MO364725.Gluing

variable {m n : ℕ}
abbrev Face (m : ℕ) := Finset (Fin m)
abbrev Family (m : ℕ) := Finset (Face m)

/-- All nonempty faces of the cone over a family on the other vertices. -/
def vertexCone (a : Fin m) (L : Family m) : Family m :=
  Finset.univ.filter fun s => s.Nonempty ∧ (s.erase a = ∅ ∨ s.erase a ∈ L)

@[simp] theorem mem_vertexCone {a : Fin m} {L : Family m} {s : Face m} :
    s ∈ vertexCone a L ↔ s.Nonempty ∧ (s.erase a = ∅ ∨ s.erase a ∈ L) := by
  simp [vertexCone]

theorem cone_complex {a : Fin m} {L : Family m} (hL : IsComplex L) :
    IsComplex (vertexCone a L) := by
  classical
  refine ⟨fun _ hs => (mem_vertexCone.mp hs).1, ?_⟩
  intro s hs t ht hts
  apply mem_vertexCone.mpr
  refine ⟨ht, ?_⟩
  by_cases he : t.erase a = ∅
  · exact Or.inl he
  · apply Or.inr
    have sub : t.erase a ⊆ s.erase a := by
      intro v hv
      obtain ⟨hne, hvt⟩ := Finset.mem_erase.mp hv
      exact Finset.mem_erase.mpr ⟨hne, hts hvt⟩
    obtain ⟨_, hs0 | hsL⟩ := mem_vertexCone.mp hs
    · rw [hs0] at sub
      exact (he (Finset.eq_empty_iff_forall_notMem.mpr (fun _ hv => Finset.notMem_empty _ (sub hv)))).elim
    · exact hL.2 _ hsL _ (Finset.nonempty_iff_ne_empty.mpr he) sub

theorem cone_acyclic (a : Fin m) (L : Family m) : Acyclic (vertexCone a L) := by
  classical
  apply OMA.R_mo_364725_R2.acyclic_cone a
  intro s hs
  obtain ⟨_, h⟩ := mem_vertexCone.mp hs
  apply mem_vertexCone.mpr
  refine ⟨⟨a, Finset.mem_insert_self _ _⟩, ?_⟩
  by_cases ha : a ∈ s
  · simpa only [Finset.insert_eq_of_mem ha] using h
  · simpa [ha] using h

theorem deletion_inter_cone {D L : Family m} {a : Fin m} (hL : IsComplex L)
    (hLD : L ⊆ D) (hoff : ∀ s ∈ D, a ∉ s) : D ∩ vertexCone a L = L := by
  classical
  ext s
  constructor
  · intro hs
    obtain ⟨hd, hc⟩ := Finset.mem_inter.mp hs
    obtain ⟨hne, h⟩ := mem_vertexCone.mp hc
    rw [Finset.erase_eq_of_notMem (hoff _ hd)] at h
    exact h.resolve_left hne.ne_empty
  · intro hs
    have hd := hLD hs
    exact Finset.mem_inter.mpr ⟨hd, mem_vertexCone.mpr
      ⟨hL.1 _ hs, Or.inr (by simpa [Finset.erase_eq_of_notMem (hoff _ hd)] using hs)⟩⟩

/-- Given completed deletion and link on the remaining vertices, insert the
distinguished vertex and reconstruct a full extension in the registered model. -/
theorem extend_from_deletion_and_link {X D L : Family m} (a : Fin m)
    (hX : IsComplex X) (hD : IsComplex D) (hL : IsComplex L)
    (dimD : HasDim D n) (dimL : ∀ s ∈ L, s.card ≤ n)
    (acD : Acyclic D) (acL : Acyclic L) (hLD : L ⊆ D)
    (hoff : ∀ s ∈ D, a ∉ s) (shared : ∃ b : Fin m, {b} ∈ L)
    (del : ∀ s ∈ X, a ∉ s → s ∈ D)
    (link : ∀ s ∈ X, a ∈ s → (s.erase a).Nonempty → s.erase a ∈ L)
    (fullD : ∀ s : Face m, a ∉ s → s.card = n → s ∈ D)
    (fullL : ∀ s : Face m, a ∉ s → s.Nonempty → s.card + 1 = n → s ∈ L) :
    ∃ Y : Family m, X ⊆ Y ∧ IsComplex Y ∧ HasDim Y n ∧ Acyclic Y ∧
      ∀ s : Face m, s.card = n → s ∈ Y := by
  classical
  let C := vertexCone a L
  have hC : IsComplex C := cone_complex hL
  have hi : D ∩ C = L := deletion_inter_cone hL hLD hoff
  obtain ⟨b, hb⟩ := shared
  have hbI : ({b} : Face m) ∈ D ∩ C := by rw [hi]; exact hb
  obtain ⟨hbD, hbC⟩ := Finset.mem_inter.mp hbI
  have hAC : Acyclic (D ∪ C) := acyclic_union_of_inter hD hC b hbD hbC acD
    (cone_acyclic a L) (by rw [hi]; exact acL)
  have hdim : HasDim (D ∪ C) n := by
    apply hasDim_union_of_card_le dimD
    intro s hs
    obtain ⟨_, hl⟩ := mem_vertexCone.mp hs
    have bound : (s.erase a).card ≤ n := by
      rcases hl with h | h
      · simp [h]
      · exact dimL _ h
    by_cases ha : a ∈ s
    · rw [Finset.card_erase_of_mem ha] at bound
      omega
    · rw [Finset.erase_eq_of_notMem ha] at bound
      omega
  refine ⟨D ∪ C, ?_, isComplex_union hD hC, hdim, hAC, ?_⟩
  · intro s hs
    by_cases ha : a ∈ s
    · apply Finset.mem_union_right
      apply mem_vertexCone.mpr
      refine ⟨hX.1 _ hs, ?_⟩
      by_cases he : s.erase a = ∅
      · exact Or.inl he
      · exact Or.inr (link _ hs ha (Finset.nonempty_iff_ne_empty.mpr he))
    · exact Finset.mem_union_left _ (del _ hs ha)
  · intro s hsize
    by_cases ha : a ∈ s
    · apply Finset.mem_union_right
      apply mem_vertexCone.mpr
      refine ⟨⟨a, ha⟩, ?_⟩
      by_cases he : s.erase a = ∅
      · exact Or.inl he
      · apply Or.inr
        apply fullL _ (Finset.notMem_erase a s) (Finset.nonempty_iff_ne_empty.mpr he)
        have hpos := Finset.card_pos.mpr (show s.Nonempty from ⟨a, ha⟩)
        rw [Finset.card_erase_of_mem ha]
        omega
    · exact Finset.mem_union_left _ (fullD _ ha hsize)

/-- Attach a finite set of complexes along their intersections with a fixed base. -/
def blockUnion (D : Family m) (S : Finset (Family m)) : Family m :=
  D ∪ S.biUnion id

/-- The base and all pieces are integral-acyclic. Pairwise overlaps lie in the
base, so the attaching intersection for a piece stays constant at every step. -/
theorem acyclic_blockUnion {D : Family m} (hD : IsComplex D) (aD : Acyclic D)
    (S : Finset (Family m))
    (pieces : ∀ K ∈ S, IsComplex K ∧ Acyclic K ∧ Acyclic (D ∩ K) ∧
      ∃ b : Fin m, ({b} : Face m) ∈ D ∧ ({b} : Face m) ∈ K)
    (overlap : ∀ K ∈ S, ∀ L ∈ S, K ≠ L → K ∩ L ⊆ D) :
    IsComplex (blockUnion D S) ∧ Acyclic (blockUnion D S) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa [blockUnion] using And.intro hD aD
  | @insert L S hL ih =>
    have sub : S ⊆ insert L S := Finset.subset_insert _ _
    have prior := ih (fun K hK => pieces K (sub hK))
      (fun K hK T hT hne => overlap K (sub hK) T (sub hT) hne)
    obtain ⟨cL, aL, aI, b, hbD, hbL⟩ := pieces L (Finset.mem_insert_self _ _)
    have inter : blockUnion D S ∩ L = D ∩ L := by
      ext t
      constructor
      · intro h
        obtain ⟨hp, ht⟩ := Finset.mem_inter.mp h
        refine Finset.mem_inter.mpr ⟨?_, ht⟩
        rcases Finset.mem_union.mp hp with hd | hu
        · exact hd
        · obtain ⟨K, hK, htk⟩ := Finset.mem_biUnion.mp hu
          have ne : K ≠ L := fun e => hL (e ▸ hK)
          exact overlap K (sub hK) L (Finset.mem_insert_self _ _) ne
            (Finset.mem_inter.mpr ⟨htk, ht⟩)
      · intro h
        obtain ⟨hd, ht⟩ := Finset.mem_inter.mp h
        exact Finset.mem_inter.mpr ⟨Finset.mem_union_left _ hd, ht⟩
    have union_eq : blockUnion D (insert L S) = blockUnion D S ∪ L := by
      simp [blockUnion, Finset.union_assoc, Finset.union_left_comm, Finset.union_comm]
    rw [union_eq]
    exact ⟨isComplex_union prior.1 cL, acyclic_union_of_inter prior.1 cL b
      (Finset.mem_union_left _ hbD) hbL prior.2 aL (by simpa only [inter] using aI)⟩

/-- A fixed-vertex gluing certificate implies the entire registered conclusion.
The face bounds, coverage and ridge inclusions are checked in the finite
families. The old dimension supplies a top simplex in the resulting union. -/
theorem extend_by_acyclic_blocks {X D : Family m} (dimX : HasDim X n)
    (hD : IsComplex D) (aD : Acyclic D) (S : Finset (Family m))
    (pieces : ∀ K ∈ S, IsComplex K ∧ Acyclic K ∧ Acyclic (D ∩ K) ∧
      ∃ b : Fin m, ({b} : Face m) ∈ D ∧ ({b} : Face m) ∈ K)
    (overlap : ∀ K ∈ S, ∀ L ∈ S, K ≠ L → K ∩ L ⊆ D)
    (capD : ∀ t ∈ D, t.card ≤ n+1)
    (capK : ∀ K ∈ S, ∀ t ∈ K, t.card ≤ n+1)
    (old : X ⊆ blockUnion D S)
    (ridges : ∀ t : Face m, t.card = n → t ∈ blockUnion D S) :
    ∃ Y : Family m, X ⊆ Y ∧ IsComplex Y ∧ HasDim Y n ∧ Acyclic Y ∧
      ∀ t : Face m, t.card = n → t ∈ Y := by
  obtain ⟨top, ht, hd⟩ := dimX.1
  obtain ⟨cx, ax⟩ := acyclic_blockUnion hD aD S pieces overlap
  refine ⟨blockUnion D S, old, cx, ⟨⟨top, old ht, hd⟩, ?_⟩, ax, ridges⟩
  intro t h
  rcases Finset.mem_union.mp h with hd | hu
  · exact capD t hd
  · obtain ⟨K, hK, ht⟩ := Finset.mem_biUnion.mp hu
    exact capK K hK t ht

/-- Remove each nonconical ridge of every carrier, and all of its cofaces,
from the full star with apex a. -/
noncomputable def patchBase (a : Fin m) (n : ℕ) (S : Finset (Family m))
    (H : Family m → Face m) (b : Family m → Fin m) : Family m := by
  classical
  exact Finset.univ.filter fun s => s.Nonempty ∧ s.card ≤ n+1 ∧
    (s.card = n+1 → a ∈ s) ∧
    ∀ K ∈ S, ∀ r : Face m, r ⊆ s → r.card = n → r ⊆ H K → b K ∈ r

private theorem mem_patchBase {a : Fin m} {S : Finset (Family m)}
    {H : Family m → Face m} {b : Family m → Fin m} {s : Face m} :
    s ∈ patchBase a n S H b ↔ s.Nonempty ∧ s.card ≤ n+1 ∧
      (s.card = n+1 → a ∈ s) ∧
      ∀ K ∈ S, ∀ r : Face m, r ⊆ s → r.card = n → r ⊆ H K → b K ∈ r := by
  simp [patchBase]

theorem patchBase_complex (a : Fin m) (n : ℕ) (S : Finset (Family m))
    (H : Family m → Face m) (b : Family m → Fin m) :
    IsComplex (patchBase a n S H b) := by
  refine ⟨fun _ hs => (mem_patchBase.mp hs).1, ?_⟩
  intro s hs t ht sub
  obtain ⟨_, cap, apex, keep⟩ := mem_patchBase.mp hs
  have le := Finset.card_le_card sub
  refine mem_patchBase.mpr ⟨ht, le.trans cap, ?_, ?_⟩
  · intro deg
    have eq := Finset.eq_of_subset_of_card_le sub (by omega)
    exact eq.symm ▸ apex (by omega)
  · intro K hK r hr
    exact keep K hK r (hr.trans sub)

/-- The cut base remains a cone at the global apex. -/
theorem patchBase_acyclic (a : Fin m) (n : ℕ) (S : Finset (Family m))
    (H : Family m → Face m) (b : Family m → Fin m)
    (center : ∀ K ∈ S, a ∈ H K → b K = a) : Acyclic (patchBase a n S H b) := by
  apply OMA.R_mo_364725_R2.acyclic_cone a
  intro s hs
  by_cases ha : a ∈ s
  · simpa only [Finset.insert_eq_of_mem ha] using hs
  obtain ⟨_, cap, apex, keep⟩ := mem_patchBase.mp hs
  have small : s.card ≤ n := by
    by_contra h
    exact ha (apex (by omega))
  refine mem_patchBase.mpr ⟨⟨a, Finset.mem_insert_self _ _⟩,
    by rw [Finset.card_insert_of_notMem ha]; omega,
    fun _ => Finset.mem_insert_self _ _, ?_⟩
  intro K hK r sub deg hR
  by_cases ar : a ∈ r
  · simpa only [center K hK (hR ar)] using ar
  · apply keep K hK r _ deg hR
    intro v hv
    exact (Finset.mem_insert.mp (sub hv)).resolve_left (fun e => ar (e ▸ hv))

private theorem patchBase_small {a : Fin m} {S : Finset (Family m)}
    {H : Family m → Face m} {b : Family m → Fin m} {t : Face m}
    (ne : t.Nonempty) (small : t.card < n) : t ∈ patchBase a n S H b := by
  refine mem_patchBase.mpr ⟨ne, by omega, fun h => by omega, ?_⟩
  intro K hK r sub deg hR
  have le := Finset.card_le_card sub
  omega

private theorem carrier_cap {a : Fin m} {S : Finset (Family m)}
    {H : Family m → Face m} {b : Family m → Fin m}
    (center : ∀ K ∈ S, a ∈ H K → b K = a) {K : Family m} (hK : K ∈ S)
    {s : Face m} (hs : s ∈ patchBase a n S H b) (sub : s ⊆ H K) :
    s.card ≤ n := by
  obtain ⟨_, cap, apex, keep⟩ := mem_patchBase.mp hs
  by_contra h
  have deg : s.card = n+1 := by omega
  have ha := apex deg
  have hr : (s.erase a).card = n := by
    have e := Finset.card_erase_of_mem ha
    omega
  have mem := keep K hK (s.erase a) (Finset.erase_subset _ _) hr
    ((Finset.erase_subset _ _).trans sub)
  rw [center K hK (sub ha)] at mem
  exact Finset.notMem_erase a s mem

/-- Every local attaching intersection is explicitly a cone at its own center. -/
theorem patchBase_acyclic_inter {a : Fin m} {S : Finset (Family m)}
    {H : Family m → Face m} {b : Family m → Fin m}
    (center : ∀ K ∈ S, a ∈ H K → b K = a)
    (separated : ∀ K ∈ S, ∀ L ∈ S, K ≠ L → ((H K) ∩ (H L)).card < n)
    {K : Family m} (hK : K ∈ S) (hb : b K ∈ H K)
    (inside : ∀ t ∈ K, t ⊆ H K)
    (full : ∀ t : Face m, t.Nonempty → t ⊆ H K → t.card ≤ n → t ∈ K) :
    Acyclic (patchBase a n S H b ∩ K) := by
  apply OMA.R_mo_364725_R2.acyclic_cone (b K)
  intro t ht
  obtain ⟨hd, hk⟩ := Finset.mem_inter.mp ht
  by_cases bt : b K ∈ t
  · simpa only [Finset.insert_eq_of_mem bt] using ht
  have sub := inside t hk
  have cap := carrier_cap center hK hd sub
  have strict : t.card < n := by
    by_contra h
    exact bt ((mem_patchBase.mp hd).2.2.2 K hK t (fun _ h => h) (by omega) sub)
  let s := insert (b K) t
  have sn : s.Nonempty := ⟨b K, Finset.mem_insert_self _ _⟩
  have size : s.card ≤ n := by
    change (insert (b K) t).card ≤ n
    rw [Finset.card_insert_of_notMem bt]
    omega
  have inH : s ⊆ H K := Finset.insert_subset hb sub
  apply Finset.mem_inter.mpr
  refine ⟨mem_patchBase.mpr ⟨sn, by omega, fun h => by omega, ?_⟩, full s sn inH size⟩
  intro L hL r rs deg rL
  have eq : r = s := Finset.eq_of_subset_of_card_le rs (by omega)
  by_cases e : K = L
  · subst L
    rw [eq]
    exact Finset.mem_insert_self _ _
  · have both : r ⊆ H K ∩ H L := fun v hv => Finset.mem_inter.mpr ⟨inH (rs hv), rL hv⟩
    have bound := Finset.card_le_card both
    have gap := separated K hK L hL e
    omega

/-- Glue completed blocks on the original vertex set. The input may have
arbitrary lower faces. Each prescribed old top simplex lies in a local piece,
and two distinct block carriers intersect in fewer than n vertices. -/
theorem extend_of_separated_blocks {X : Family m} (nlarge : 2 ≤ n)
    (hX : IsComplex X) (dimX : HasDim X n) (a : Fin m)
    (S : Finset (Family m)) (H : Family m → Face m) (b : Family m → Fin m)
    (center : ∀ K ∈ S, a ∈ H K → b K = a)
    (separated : ∀ K ∈ S, ∀ L ∈ S, K ≠ L → ((H K) ∩ (H L)).card < n)
    (local_data : ∀ K ∈ S, IsComplex K ∧ Acyclic K ∧ b K ∈ H K ∧
      (∀ t ∈ K, t ⊆ H K ∧ t.card ≤ n+1) ∧
      ∀ t : Face m, t.Nonempty → t ⊆ H K → t.card ≤ n → t ∈ K)
    (cover : ∀ t ∈ X, t.card = n+1 → ∃ K ∈ S, t ∈ K) :
    ∃ Y : Family m, X ⊆ Y ∧ IsComplex Y ∧ HasDim Y n ∧ Acyclic Y ∧
      ∀ t : Face m, t.card = n → t ∈ Y := by
  classical
  let D := patchBase a n S H b
  have lower (t : Face m) (ne : t.Nonempty) (le : t.card ≤ n) : t ∈ blockUnion D S := by
    by_cases contained : ∃ K ∈ S, t ⊆ H K
    · obtain ⟨K, hk, sub⟩ := contained
      have mem := (local_data K hk).2.2.2.2 t ne sub le
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨K, hk, mem⟩)
    · apply Finset.mem_union_left
      refine mem_patchBase.mpr ⟨ne, by omega, fun h => by omega, ?_⟩
      intro K hK r sub deg block
      have eq : r = t := Finset.eq_of_subset_of_card_le sub (by omega)
      exact (contained ⟨K, hK, eq ▸ block⟩).elim
  apply extend_by_acyclic_blocks dimX (patchBase_complex a n S H b)
    (patchBase_acyclic a n S H b center) S
  · intro K hK
    obtain ⟨cK, aK, hb, cf, full⟩ := local_data K hK
    have inside := fun t ht => (cf t ht).1
    refine ⟨cK, aK, patchBase_acyclic_inter center separated hK hb inside full, b K, ?_, ?_⟩
    · exact patchBase_small (Finset.singleton_nonempty _) (by rw [Finset.card_singleton]; omega)
    · apply full _ (Finset.singleton_nonempty _)
      · exact Finset.singleton_subset_iff.mpr hb
      · rw [Finset.card_singleton]
        omega
  · intro K hK L hL ne t ht
    obtain ⟨tk, tl⟩ := Finset.mem_inter.mp ht
    have kdata := local_data K hK
    have ldata := local_data L hL
    have both : t ⊆ H K ∩ H L := fun v hv => Finset.mem_inter.mpr
      ⟨(kdata.2.2.2.1 t tk).1 hv, (ldata.2.2.2.1 t tl).1 hv⟩
    exact patchBase_small (kdata.1.1 t tk)
      (lt_of_le_of_lt (Finset.card_le_card both) (separated K hK L hL ne))
  · exact fun _ ht => (mem_patchBase.mp ht).2.1
  · exact fun K hK t ht => ((local_data K hK).2.2.2.1 t ht).2
  · intro t ht
    by_cases le : t.card ≤ n
    · exact lower t (hX.1 t ht) le
    · have high := dimX.2 t ht
      obtain ⟨K, hk, mem⟩ := cover t ht (by omega)
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨K, hk, mem⟩)
  · intro t deg
    exact lower t (Finset.card_pos.mp (by omega)) deg.le

/-- The full simplex on H in the statement's nonempty-face convention. -/
def fullBlock (H : Face m) : Family m :=
  Finset.univ.filter fun t => t.Nonempty ∧ t ⊆ H

private theorem mem_fullBlock {H t : Face m} : t ∈ fullBlock H ↔ t.Nonempty ∧ t ⊆ H := by
  simp [fullBlock]

private def carrierOf (K : Family m) : Face m := K.biUnion id

private theorem carrier_fullBlock (H : Face m) : carrierOf (fullBlock H) = H := by
  ext v
  constructor
  · intro hv
    obtain ⟨t, ht, hvt⟩ := Finset.mem_biUnion.mp hv
    exact (mem_fullBlock.mp ht).2 hvt
  · intro hv
    apply Finset.mem_biUnion.mpr
    exact ⟨{v}, mem_fullBlock.mpr ⟨Finset.singleton_nonempty _, Finset.singleton_subset_iff.mpr hv⟩,
      Finset.mem_singleton_self v⟩

private theorem fullBlock_complex (H : Face m) : IsComplex (fullBlock H) := by
  refine ⟨fun _ ht => (mem_fullBlock.mp ht).1, ?_⟩
  intro s hs t ht sub
  exact mem_fullBlock.mpr ⟨ht, sub.trans (mem_fullBlock.mp hs).2⟩

private theorem fullBlock_acyclic {H : Face m} {v : Fin m} (hv : v ∈ H) :
    Acyclic (fullBlock H) := by
  apply OMA.R_mo_364725_R2.acyclic_cone v
  intro t ht
  exact mem_fullBlock.mpr ⟨⟨v, Finset.mem_insert_self _ _⟩,
    Finset.insert_subset hv (mem_fullBlock.mp ht).2⟩

/-- Prescribed top simplices meeting in fewer than n vertices always extend
on the original vertices, independently of the lower-dimensional input. -/
theorem extend_of_pairwise_top {X : Family m} (nlarge : 2 ≤ n)
    (hX : IsComplex X) (dimX : HasDim X n)
    (separated : ∀ F ∈ X, F.card = n+1 → ∀ G ∈ X, G.card = n+1 →
      F ≠ G → (F ∩ G).card < n) :
    ∃ Y : Family m, X ⊆ Y ∧ IsComplex Y ∧ HasDim Y n ∧ Acyclic Y ∧
      ∀ t : Face m, t.card = n → t ∈ Y := by
  classical
  obtain ⟨F₀, hF₀, _⟩ := dimX.1
  obtain ⟨a, _⟩ := hX.1 F₀ hF₀
  let T := X.filter fun t => t.card = n+1
  let S := T.image fullBlock
  let H : Family m → Face m := carrierOf
  let b (K : Family m) : Fin m :=
    if a ∈ H K then a else if h : (H K).Nonempty then h.choose else a
  have repr (K : Family m) (hk : K ∈ S) : ∃ F ∈ T, fullBlock F = K :=
    Finset.mem_image.mp hk
  have center (K : Family m) (_ : K ∈ S) (ha : a ∈ H K) : b K = a := by simp [b, ha]
  have cb (K : Family m) (hk : K ∈ S) : b K ∈ H K := by
    obtain ⟨F, hf, rfl⟩ := repr K hk
    have ne : (H (fullBlock F)).Nonempty := by
      change (carrierOf (fullBlock F)).Nonempty
      rw [carrier_fullBlock]
      exact hX.1 F (Finset.mem_filter.mp hf).1
    by_cases ha : a ∈ H (fullBlock F)
    · simpa only [b, if_pos ha] using ha
    · simp only [b, if_neg ha, dif_pos ne]
      exact ne.choose_spec
  apply extend_of_separated_blocks nlarge hX dimX a S H b center
  · intro K hk L hl hne
    obtain ⟨F, hf, rfl⟩ := repr K hk
    obtain ⟨G, hg, rfl⟩ := repr L hl
    obtain ⟨fx, fd⟩ := Finset.mem_filter.mp hf
    obtain ⟨gx, gd⟩ := Finset.mem_filter.mp hg
    change ((carrierOf (fullBlock F)) ∩ (carrierOf (fullBlock G))).card < n
    rw [carrier_fullBlock, carrier_fullBlock]
    exact separated F fx fd G gx gd (fun e => hne (congrArg fullBlock e))
  · intro K hk
    have hb := cb K hk
    obtain ⟨F, hf, rfl⟩ := repr K hk
    change b (fullBlock F) ∈ carrierOf (fullBlock F) at hb
    rw [carrier_fullBlock] at hb
    change IsComplex (fullBlock F) ∧ Acyclic (fullBlock F) ∧
      b (fullBlock F) ∈ carrierOf (fullBlock F) ∧
      (∀ t ∈ fullBlock F, t ⊆ carrierOf (fullBlock F) ∧ t.card ≤ n+1) ∧
      ∀ t : Face m, t.Nonempty → t ⊆ carrierOf (fullBlock F) → t.card ≤ n → t ∈ fullBlock F
    rw [carrier_fullBlock]
    refine ⟨fullBlock_complex F, fullBlock_acyclic hb, hb, ?_,
      fun _ ne sub _ => mem_fullBlock.mpr ⟨ne, sub⟩⟩
    intro t ht
    have sub := (mem_fullBlock.mp ht).2
    have size := (Finset.mem_filter.mp hf).2
    exact ⟨sub, (Finset.card_le_card sub).trans size.le⟩
  · intro t ht deg
    have hT : t ∈ T := Finset.mem_filter.mpr ⟨ht, deg⟩
    exact ⟨fullBlock t, Finset.mem_image.mpr ⟨t, hT, rfl⟩,
      mem_fullBlock.mpr ⟨hX.1 t ht, fun _ h => h⟩⟩

end W112.Vertex
