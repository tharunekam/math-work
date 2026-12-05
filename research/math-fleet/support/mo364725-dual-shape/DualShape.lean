import OMAReductions.R_mo_364725_R2

/-! Finite Alexander-dual geometry on the original ordered vertex set. The
augmented intermediate families include the empty face when it belongs to the
complex. The registered outer geometry uses only nonempty faces. -/
namespace W112.DualShape

open OMA.S_mo_364725

abbrev Face (m : ℕ) := Finset (Fin m)
abbrev Family (m : ℕ) := Finset (Face m)

variable {m n d : ℕ}

def augmented (X : Family m) : Family m := insert ∅ X
def registered (K : Family m) : Family m := K.erase ∅
def dual (K : Family m) : Family m := Finset.univ.filter fun s => sᶜ ∉ K
def Down (K : Family m) : Prop := ∀ ⦃s t : Face m⦄, s ∈ K → t ⊆ s → t ∈ K

theorem mem_dual {K : Family m} {s : Face m} : s ∈ dual K ↔ sᶜ ∉ K := by
  simp [dual]

theorem dual_involutive (K : Family m) : dual (dual K) = K := by
  ext s
  simp only [mem_dual, compl_compl, not_not]

theorem dual_antitone {A B : Family m} (h : A ⊆ B) : dual B ⊆ dual A := by
  intro s hs
  exact mem_dual.mpr (fun ha => (mem_dual.mp hs) (h ha))

theorem dual_down {K : Family m} (h : Down K) : Down (dual K) := by
  intro s t hs sub
  apply mem_dual.mpr
  intro ht
  apply (mem_dual.mp hs)
  apply h ht
  intro v hv
  exact Finset.mem_compl.mpr (fun hvt => (Finset.mem_compl.mp hv) (sub hvt))

theorem augmented_down {X : Family m} (c : IsComplex X) : Down (augmented X) := by
  intro s t hs sub
  by_cases empty : t = ∅
  · exact empty.symm ▸ Finset.mem_insert_self _ _
  have ne := Finset.nonempty_iff_ne_empty.mpr empty
  rcases Finset.mem_insert.mp hs with eq | old
  · obtain ⟨v,hv⟩ := ne
    exact False.elim (Finset.notMem_empty v (eq ▸ sub hv))
  · exact Finset.mem_insert_of_mem (c.2 s old t ne sub)

theorem registered_complex {K : Family m} (h : Down K) : IsComplex (registered K) := by
  constructor
  · intro s hs
    exact Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hs).1
  · intro s hs t ne sub
    exact Finset.mem_erase.mpr ⟨ne.ne_empty, h (Finset.mem_erase.mp hs).2 sub⟩

theorem registered_augmented {X : Family m} (c : IsComplex X) : registered (augmented X) = X := by
  have hn : (∅ : Face m) ∉ X := fun h => (c.1 _ h).ne_empty rfl
  exact Finset.erase_insert hn

theorem complement_card (s : Face m) : s.card + sᶜ.card = m := by
  have h : sᶜ.card = m - s.card := by rw [Finset.card_compl, Fintype.card_fin]
  have le : s.card ≤ m := by simpa using Finset.card_le_card (Finset.subset_univ s)
  omega

def candidate (T : Family m) : Family m := registered (dual T)

/-- Exact finite shape of the registered extension produced by dualizing a
spanning candidate. Neither acyclicity nor a chain comparison is used here. -/
theorem forward {X T : Family m} (hdim : m = n+d+2) (hn : 0 < n)
    (cx : IsComplex X) (dim : HasDim X n) (vx : ∀ v : Fin m, {v} ∈ X)
    (ct : Down T) (sub : T ⊆ dual (augmented X))
    (lower : ∀ t : Face m, t.card ≤ d → t ∈ T)
    (cap : ∀ t ∈ T, t.card ≤ d+1) :
    X ⊆ candidate T ∧ IsComplex (candidate T) ∧ HasDim (candidate T) n ∧
      (∀ v : Fin m, {v} ∈ candidate T) ∧ ∀ s : Face m, s.card = n → s ∈ candidate T := by
  have inc : X ⊆ candidate T := by
    intro s hs
    refine Finset.mem_erase.mpr ⟨(cx.1 s hs).ne_empty, mem_dual.mpr ?_⟩
    intro co
    have no : s ∉ augmented X := by simpa only [compl_compl] using mem_dual.mp (sub co)
    exact no (Finset.mem_insert_of_mem hs)
  have cy := registered_complex (dual_down ct)
  obtain ⟨t,ht,sz⟩ := dim.1
  refine ⟨inc, cy, ⟨⟨t,inc ht,sz⟩, ?_⟩, fun v => inc (vx v), ?_⟩
  · intro s hs
    have excluded := mem_dual.mp (Finset.mem_erase.mp hs).2
    have ct' := complement_card s
    by_contra big
    exact excluded (lower sᶜ (by omega))
  · intro s hs
    have ne : s.Nonempty := Finset.card_pos.mp (by omega)
    refine Finset.mem_erase.mpr ⟨ne.ne_empty, mem_dual.mpr ?_⟩
    intro present
    have hi := cap sᶜ present
    have ct' := complement_card s
    omega

/-- All sizes up to n belong to the augmented family if all n-sets are
faces of a registered complex. This includes the empty set. -/
theorem full_below {Y : Family m} (cy : IsComplex Y) (hm : n ≤ m)
    (full : ∀ s : Face m, s.card = n → s ∈ Y)
    (s : Face m) (size : s.card ≤ n) : s ∈ augmented Y := by
  have bound : n ≤ (Finset.univ : Face m).card := by simpa using hm
  obtain ⟨t,sub,_,eq⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ s) size bound
  exact augmented_down cy (Finset.mem_insert_of_mem (full t eq)) sub

/-- An existing extension gives a downward-closed dual candidate, retains all
dual lower faces, and has no face larger than d+1. -/
theorem reverse_geometry {X Y : Family m} (hdim : m = n+d+2)
    (inc : X ⊆ Y) (cy : IsComplex Y) (dim : HasDim Y n)
    (full : ∀ s : Face m, s.card = n → s ∈ Y) :
    Down (dual (augmented Y)) ∧ dual (augmented Y) ⊆ dual (augmented X) ∧
      (∀ t : Face m, t.card ≤ d → t ∈ dual (augmented Y)) ∧
      ∀ t ∈ dual (augmented Y), t.card ≤ d+1 := by
  refine ⟨dual_down (augmented_down cy), dual_antitone ?_, ?_, ?_⟩
  · intro s hs
    rcases Finset.mem_insert.mp hs with eq | h
    · exact eq.symm ▸ Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (inc h)
  · intro t small
    apply mem_dual.mpr
    intro present
    have cnt := complement_card t
    rcases Finset.mem_insert.mp present with empty | h
    · have zero : tᶜ.card = 0 := by rw [empty, Finset.card_empty]
      omega
    · have bound := dim.2 tᶜ h
      omega
  · intro t ht
    have no := mem_dual.mp ht
    have cnt := complement_card t
    by_contra big
    exact no (full_below cy (by omega) full tᶜ (by omega))

theorem forward_roundtrip {T : Family m} (hdim : m = n+d+2)
    (cap : ∀ t ∈ T, t.card ≤ d+1) : dual (augmented (candidate T)) = T := by
  have absent : (Finset.univ : Face m) ∉ T := by
    intro present
    have bound := cap _ present
    rw [Finset.card_univ, Fintype.card_fin] at bound
    omega
  have empty : (∅ : Face m) ∈ dual T := mem_dual.mpr (by simpa using absent)
  have eq : augmented (candidate T) = dual T := Finset.insert_erase empty
  rw [eq, dual_involutive]

theorem reverse_roundtrip {Y : Family m} (cy : IsComplex Y) :
    candidate (dual (augmented Y)) = Y := by
  change registered (dual (dual (augmented Y))) = Y
  rw [dual_involutive, registered_augmented cy]

/-- Final assembly on the exact original vertices once the integral chain
comparison supplies acyclicity of the dual candidate. -/
theorem registered_conclusion {X T : Family m} (hdim : m = n+d+2) (hn : 0 < n)
    (cx : IsComplex X) (dim : HasDim X n) (vx : ∀ v : Fin m, {v} ∈ X)
    (ct : Down T) (sub : T ⊆ dual (augmented X))
    (lower : ∀ t : Face m, t.card ≤ d → t ∈ T)
    (cap : ∀ t ∈ T, t.card ≤ d+1) (acyclic : Acyclic (candidate T)) :
    ∃ Y : Family m, X ⊆ Y ∧ IsComplex Y ∧ HasDim Y n ∧ Acyclic Y ∧
      ∀ s : Face m, s.card = n → s ∈ Y := by
  obtain ⟨inc,cy,dy,_,full⟩ := forward hdim hn cx dim vx ct sub lower cap
  exact ⟨candidate T,inc,cy,dy,acyclic,full⟩

/-- Registered geometric candidates for the affinely fixed original ground. -/
def Extensions (X : Family m) (n : ℕ) :=
  {Y : Family m // X ⊆ Y ∧ IsComplex Y ∧ HasDim Y n ∧
    ∀ s : Face m, s.card = n → s ∈ Y}

/-- Downward-closed dual candidates with their exact lower and upper size constraints. -/
def DualCandidates (X : Family m) (d : ℕ) :=
  {T : Family m // Down T ∧ T ⊆ dual (augmented X) ∧
    (∀ t : Face m, t.card ≤ d → t ∈ T) ∧ ∀ t ∈ T, t.card ≤ d+1}

/-- On the original finite ground the two constructions are an actual
equivalence of geometric candidates, with no loss of small or empty faces. -/
def geometryEquiv {X : Family m} (hdim : m = n+d+2) (hn : 0<n)
    (cx : IsComplex X) (dim : HasDim X n) (vx : ∀ v : Fin m, {v} ∈ X) :
    DualCandidates X d ≃ Extensions X n where
  toFun t :=
    let out := forward hdim hn cx dim vx t.property.1 t.property.2.1
      t.property.2.2.1 t.property.2.2.2
    ⟨candidate t.val,out.1,out.2.1,out.2.2.1,out.2.2.2.2⟩
  invFun y := ⟨dual (augmented y.val),reverse_geometry hdim y.property.1 y.property.2.1
    y.property.2.2.1 y.property.2.2.2⟩
  left_inv t := Subtype.ext (forward_roundtrip hdim t.property.2.2.2)
  right_inv y := Subtype.ext (reverse_roundtrip y.property.2.1)

/-- The equivalence sends each candidate to the literal de-augmented complement. -/
theorem geometryEquiv_apply {X : Family m} (hdim : m = n+d+2) (hn : 0<n)
    (cx : IsComplex X) (dim : HasDim X n) (vx : ∀ v : Fin m, {v} ∈ X)
    (t : DualCandidates X d) :
    (geometryEquiv hdim hn cx dim vx t).val = candidate t.val := rfl

end W112.DualShape
