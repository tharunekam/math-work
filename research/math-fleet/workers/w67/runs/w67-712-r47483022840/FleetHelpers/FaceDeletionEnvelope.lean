import Mathlib

namespace FleetHelpers.FaceDeletionEnvelope
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V]

def outside (S : Finset V) := univ \ S
def dropVertex (F : Finset (Finset V)) (v : V) := F.filter (fun T => v ∉ T)
def separate (F : Finset (Finset V)) (S : Finset V) := F.filter (fun T => Disjoint T S)
def through (F : Finset (Finset V)) (S : Finset V) := F.filter (fun T => S ⊆ T)

theorem deletionCount (F : Finset (Finset V)) (S : Finset V) :
    (∑ v ∈ outside S, (dropVertex F v).card) = ∑ T ∈ F, (outside S \ T).card := by
  classical
  simp_rw [dropVertex, Finset.card_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro T _
  simpa [Finset.sdiff_eq_filter] using
    (Finset.card_filter (s := outside S) (p := fun v => v ∉ T)).symm

theorem edgeCount (S T : Finset V) (hs : S.Nonempty) :
    (outside S).card + 1 + (if S ⊆ T then S.card - 1 else 0) ≤
      (outside S \ T).card + T.card + (if Disjoint T S then 1 else 0) := by
  classical
  have a := Finset.card_sdiff_add_card_inter (outside S) T
  have b := Finset.card_sdiff_add_card_inter T S
  have e : outside S ∩ T = T \ S := by ext v; simp [outside, and_comm]
  rw [e] at a
  have hp := Finset.card_pos.mpr hs
  by_cases h : S ⊆ T
  · have eq : T ∩ S = S := Finset.inter_eq_right.mpr h
    rw [eq] at b
    simp only [h, ↓reduceIte]
    split <;> omega
  · simp only [h, ↓reduceIte, Nat.add_zero]
    by_cases z : Disjoint T S
    · simp only [z, ↓reduceIte]
      omega
    · simp only [z, ↓reduceIte]
      have pos : 0 < (T ∩ S).card := Finset.card_pos.mpr (Finset.not_disjoint_iff_nonempty_inter.mp z)
      omega

theorem familyCount (F : Finset (Finset V)) (S : Finset V) (r : ℕ)
    (hs : S.Nonempty) (hu : ∀ T ∈ F, T.card = r) :
    F.card * ((outside S).card+1) + (through F S).card * (S.card-1) ≤
      (∑ v ∈ outside S, (dropVertex F v).card) + F.card*r + (separate F S).card := by
  classical
  have total := Finset.sum_le_sum (s := F) (fun T _ => edgeCount S T hs)
  simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at total
  have size : (∑ T ∈ F, T.card) = F.card*r := by
    rw [Finset.sum_congr rfl hu]
    simp
  rw [deletionCount, ←size]
  have wt : (∑ T ∈ F, if S ⊆ T then S.card-1 else 0) = (through F S).card*(S.card-1) := by
    rw [← Finset.sum_filter]
    simp [through]
  have wc : (∑ T ∈ F, if Disjoint T S then 1 else 0) = (separate F S).card := by
    exact (Finset.card_filter (s := F) (p := fun T => Disjoint T S)).symm
  rw [wt,wc] at total
  simpa [Nat.mul_add] using total

def extensions (F : Finset (Finset V)) (S : Finset V) :=
  (outside S).filter (fun v => insert v S ∈ F)

omit [Fintype V] in
theorem uniqueExtension (F : Finset (Finset V)) (S T : Finset V) (v : V)
    (hu : ∀ T ∈ F, T.card = S.card+1) (hT : T ∈ F)
    (hS : S ⊆ T) (hv : v ∉ S) (hvT : v ∈ T) : insert v S = T := by
  apply Finset.eq_of_subset_of_card_le (Finset.insert_subset hvT hS)
  rw [hu T hT, Finset.card_insert_of_notMem hv]

theorem throughImage (F : Finset (Finset V)) (S : Finset V)
    (hu : ∀ T ∈ F, T.card = S.card+1) :
    (extensions F S).image (fun v => insert v S) = through F S := by
  classical
  ext T
  simp only [mem_image, extensions, mem_filter, outside, mem_sdiff, mem_univ, true_and, through]
  constructor
  · rintro ⟨v, ⟨hv, h⟩, rfl⟩
    exact ⟨h, subset_insert _ _⟩
  · rintro ⟨hT, hS⟩
    have pos : (T \ S).Nonempty := by
      apply Finset.card_pos.mp
      rw [Finset.card_sdiff_of_subset hS, hu T hT]
      omega
    obtain ⟨v, hv⟩ := pos
    obtain ⟨hvT, hvS⟩ := Finset.mem_sdiff.mp hv
    have eq := uniqueExtension F S T v hu hT hS hvS hvT
    exact ⟨v, ⟨hvS, by simpa [eq] using hT⟩, eq⟩

omit [Fintype V] in
theorem throughDrop (F : Finset (Finset V)) (S : Finset V) (v : V)
    (hu : ∀ T ∈ F, T.card = S.card+1) (hv : v ∉ S) :
    through (dropVertex F v) S = (through F S).erase (insert v S) := by
  classical
  ext T
  simp only [through,dropVertex,mem_filter,mem_erase]
  constructor
  · rintro ⟨⟨ht,hn⟩,hs⟩
    exact ⟨fun h => hn (h ▸ mem_insert_self _ _),ht,hs⟩
  · rintro ⟨hne,ht,hs⟩
    exact ⟨⟨ht,fun h => hne (uniqueExtension F S T v hu ht hs hv h).symm⟩,hs⟩

theorem extensionCard (F : Finset (Finset V)) (S : Finset V)
    (hu : ∀ T ∈ F, T.card = S.card+1) : (extensions F S).card = (through F S).card := by
  classical
  rw [← throughImage F S hu]
  apply Eq.symm
  apply Finset.card_image_of_injOn
  intro v hv w hw h
  have hvS : v ∉ S := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hv).1).2
  change insert v S = insert w S at h
  have hvw : v ∈ insert w S := by rw [←h]; exact mem_insert_self _ _
  exact (Finset.mem_insert.mp hvw).resolve_right hvS

theorem splitSum (F : Finset (Finset V)) (S : Finset V) (lo hi : ℕ)
    (hu : ∀ T ∈ F, T.card = S.card+1)
    (bounds : ∀ v ∈ outside S, (dropVertex F v).card ≤ if insert v S ∈ F then lo else hi) :
    (∑ v ∈ outside S, (dropVertex F v).card) ≤
      (through F S).card * lo + ((outside S).card - (through F S).card) * hi := by
  classical
  have inside : extensions F S ⊆ outside S := filter_subset _ _
  have total := Finset.sum_le_sum bounds
  rw [Finset.sum_ite] at total
  have eq : (outside S).filter (fun v => insert v S ∉ F) = outside S \ extensions F S := by
    ext v
    simp [extensions]
    tauto
  rw [eq] at total
  simp only [Finset.sum_const, nsmul_eq_mul, Nat.cast_id] at total
  change _ ≤ (extensions F S).card * lo + (outside S \ extensions F S).card * hi at total
  rw [Finset.card_sdiff_of_subset inside, extensionCard F S hu] at total
  exact total

theorem envelope (F : Finset (Finset V)) (S : Finset V) (lo hi : ℕ)
    (hs : S.Nonempty) (hu : ∀ T ∈ F, T.card = S.card+1)
    (bounds : ∀ v ∈ outside S, (dropVertex F v).card ≤ if insert v S ∈ F then lo else hi) :
    F.card * ((outside S).card+1) + (through F S).card * (S.card-1) ≤
      (through F S).card * lo + ((outside S).card-(through F S).card) * hi +
      F.card*(S.card+1) + (separate F S).card :=
  (familyCount F S (S.card+1) hs hu).trans
    (Nat.add_le_add_right (Nat.add_le_add_right (splitSum F S lo hi hu bounds) _) _)

theorem orderSeventeen {E q : ℕ} (core : q ≤ 275)
    (bound : E*16+13 ≤ 13*332+2*329+E*3+q) : E ≤ 402 := by omega

end FleetHelpers.FaceDeletionEnvelope
