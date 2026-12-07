import SplitDyadicNorm

namespace Erdos132.SplitTerminalMatching
open Finset Erdos132.PlanarGram
open OMA.S_erdos_132 (rareDistances pairMultiplicity)

/-- Equal first-difference depths in a binary tree force the two other
endpoints to agree to strictly greater depth. The two local trees can
have unrelated prefix types. -/
theorem binary_deeper {X P : Type*} (A : Finset X)
    (v : X → X → ℕ) (prefix : ℕ → X → P) (bit : ℕ → X → Bool)
    (ge_model : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → ∀ k,
      k ≤ v x y ↔ prefix k x = prefix k y)
    (eq_model : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → ∀ k,
      v x y = k ↔ prefix k x = prefix k y ∧ bit k x ≠ bit k y)
    (x : X) (hx : x ∈ A) (y : X) (hy : y ∈ A) (z : X) (hz : z ∈ A)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) (k : ℕ)
    (hxy : v x y = k) (hxz : v x z = k) : k < v y z := by
  obtain ⟨p₁,b₁⟩ := (eq_model x hx y hy xy k).mp hxy
  obtain ⟨p₂,b₂⟩ := (eq_model x hx z hz xz k).mp hxz
  have pp : prefix k y = prefix k z := p₁.symm.trans p₂
  have bb : bit k y = bit k z := by
    generalize e₁ : bit k x = a at b₁ b₂
    generalize e₂ : bit k y = b at b₁ ⊢
    generalize e₃ : bit k z = c at b₂ ⊢
    cases a <;> cases b <;> cases c <;> simp_all
  have ge := (ge_model y hy z hz yz k).mpr pp
  by_contra! h
  have eq : v y z = k := by omega
  exact ((eq_model y hy z hz yz k).mp eq).2 bb

/-- At the maximal realized sum, each ordered split is a matching:
a repeated split at a vertex would force a strictly larger sum. -/
theorem terminal_neighbor_unique {X : Type*} (A : Finset X)
    (l r : X → X → ℕ)
    (dl : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x ≠ y → x ≠ z → y ≠ z →
      l x y = l x z → l x y < l y z)
    (dr : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x ≠ y → x ≠ z → y ≠ z →
      r x y = r x z → r x y < r y z)
    (K : ℕ) (upper : ∀ y ∈ A, ∀ z ∈ A, y ≠ z → l y z + r y z ≤ K)
    (x : X) (hx : x ∈ A) (y : X) (hy : y ∈ A) (z : X) (hz : z ∈ A)
    (xy : x ≠ y) (xz : x ≠ z)
    (hxy : l x y + r x y = K) (hxz : l x z + r x z = K)
    (same : l x y = l x z) : y = z := by
  by_contra yz
  have eq : r x y = r x z := by omega
  have hl := dl x hx y hy z hz xy xz yz same
  have hr := dr x hx y hy z hz xy xz yz eq
  have hu := upper y hy z hz yz
  omega

/-- For a single physical label at a maximal split grade, its ordered
edge count is bounded by the number of sites times the number of
realized left levels of that label. No uniqueness-of-sum hypothesis. -/
theorem terminal_edge_bound (A : Finset Plane)
    (l r : Plane → Plane → ℕ)
    (dl : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x ≠ y → x ≠ z → y ≠ z →
      l x y = l x z → l x y < l y z)
    (dr : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x ≠ y → x ≠ z → y ≠ z →
      r x y = r x z → r x y < r y z)
    (K : ℕ) (upper : ∀ y ∈ A, ∀ z ∈ A, y ≠ z → l y z + r y z ≤ K)
    (d : ℝ) (T : Finset ℕ)
    (model : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → dist x y = d →
      l x y + r x y = K ∧ l x y ∈ T) :
    (A.offDiag.filter (fun p => dist p.1 p.2 = d)).card ≤ A.card * T.card := by
  classical
  let E := A.offDiag.filter (fun p => dist p.1 p.2 = d)
  have bound (x : Plane) :
      (E.filter (fun p => p.1 = x)).card ≤ T.card := by
    apply card_le_card_of_injOn (fun p : Plane × Plane => l p.1 p.2)
    · intro p hp
      obtain ⟨he,_⟩ := mem_filter.mp hp
      obtain ⟨hm,hd⟩ := mem_filter.mp he
      obtain ⟨ha,hb,ne⟩ := mem_offDiag.mp hm
      exact (model p.1 ha p.2 hb ne hd).2
    · intro p hp q hq eq
      obtain ⟨he,hp₁⟩ := mem_filter.mp hp
      obtain ⟨hf,hq₁⟩ := mem_filter.mp hq
      obtain ⟨hm,hd⟩ := mem_filter.mp he
      obtain ⟨hn,hd'⟩ := mem_filter.mp hf
      obtain ⟨ha,hb,ne⟩ := mem_offDiag.mp hm
      obtain ⟨hc,hh,ne'⟩ := mem_offDiag.mp hn
      have first : p.1 = q.1 := hp₁.trans hq₁.symm
      have s₁ := (model p.1 ha p.2 hb ne hd).1
      have s₂ := (model q.1 hc q.2 hh ne' hd').1
      rw [← first] at s₂ ne' eq
      exact Prod.ext first (terminal_neighbor_unique A l r dl dr K upper
        p.1 ha p.2 hb q.2 hh ne ne' s₁ s₂ eq)
  calc
    E.card = ∑ x ∈ A, (E.filter (fun p => p.1 = x)).card :=
      card_eq_sum_card_fiberwise (fun p hp => (mem_offDiag.mp (mem_filter.mp hp).1).1)
    _ ≤ ∑ x ∈ A, T.card := sum_le_sum (fun x _ => bound x)
    _ = A.card * T.card := by simp

theorem terminal_two_splits_rare (A : Finset Plane)
    (l r : Plane → Plane → ℕ)
    (dl : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x ≠ y → x ≠ z → y ≠ z →
      l x y = l x z → l x y < l y z)
    (dr : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x ≠ y → x ≠ z → y ≠ z →
      r x y = r x z → r x y < r y z)
    (K : ℕ) (upper : ∀ y ∈ A, ∀ z ∈ A, y ≠ z → l y z + r y z ≤ K)
    (d : ℝ) (hd : d ∈ A.offDiag.image (fun p => dist p.1 p.2))
    (T : Finset ℕ) (small : T.card ≤ 2)
    (model : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → dist x y = d →
      l x y + r x y = K ∧ l x y ∈ T) : d ∈ rareDistances A := by
  classical
  have h := terminal_edge_bound A l r dl dr K upper d T model
  have h' : (A.offDiag.filter (fun p => dist p.1 p.2 = d)).card ≤ 2 * A.card := by
    calc
      _ ≤ A.card * T.card := h
      _ ≤ A.card * 2 := Nat.mul_le_mul_left _ small
      _ = 2 * A.card := Nat.mul_comm _ _
  exact mem_filter.mpr ⟨hd,Erdos132.CollinearRare.realized_pos hd,
    Nat.div_le_of_le_mul h'⟩

/-- A positive terminal label with at most two realized splits is a
second rare label, provided the unit grade already has a rare label. -/
theorem two_rare_of_terminal_two_splits (A : Finset Plane)
    (l r : Plane → Plane → ℕ)
    (dl : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x ≠ y → x ≠ z → y ≠ z →
      l x y = l x z → l x y < l y z)
    (dr : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x ≠ y → x ≠ z → y ≠ z →
      r x y = r x z → r x y < r y z)
    (grade : ℝ → ℕ) (K : ℕ) (positive : 0 < K)
    (upper : ∀ y ∈ A, ∀ z ∈ A, y ≠ z → l y z + r y z ≤ K)
    (d : ℝ) (hd : d ∈ A.offDiag.image (fun p => dist p.1 p.2))
    (dg : grade d = K) (T : Finset ℕ) (small : T.card ≤ 2)
    (model : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → dist x y = d →
      l x y + r x y = K ∧ l x y ∈ T)
    (unit : ∃ e ∈ rareDistances A, grade e = 0) : 2 ≤ (rareDistances A).card := by
  classical
  obtain ⟨e,he,eg⟩ := unit
  have hr := terminal_two_splits_rare A l r dl dr K upper d hd T small model
  have ne : d ≠ e := by
    intro eq
    rw [eq,eg] at dg
    omega
  have h := Finset.one_lt_card.mpr ⟨d,hr,e,he,ne⟩
  omega

end Erdos132.SplitTerminalMatching

#print axioms Erdos132.SplitTerminalMatching.binary_deeper
#print axioms Erdos132.SplitTerminalMatching.terminal_neighbor_unique
#print axioms Erdos132.SplitTerminalMatching.terminal_edge_bound
#print axioms Erdos132.SplitTerminalMatching.terminal_two_splits_rare
#print axioms Erdos132.SplitTerminalMatching.two_rare_of_terminal_two_splits
