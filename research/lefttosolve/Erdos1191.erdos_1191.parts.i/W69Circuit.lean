import W69Rectangle

/-! # A linear bound on the size of a Sidon output of a translation circuit -/

namespace W69Circuit

/-- In a finite acyclic union-and-translation circuit, a nonsingleton Sidon
output has at most one value per wire. Nodes of support size at most one may
be treated as input nodes. Each other node is the union of its translated
predecessor supports. The rank is any topological numbering. -/
theorem ncard_le_wires {Vertex Edge : Type*} (edges : Finset Edge)
    (src dst : Edge → Vertex) (shift : Edge → ℕ) (rank : Vertex → ℕ)
    (S : Vertex → Set ℕ) (root : Vertex) (hsidon : IsSidon (S root))
    (hroot : ¬ (S root).Subsingleton)
    (hrank : ∀ e ∈ edges, rank (src e) < rank (dst e))
    (hmap : ∀ e ∈ edges, ∀ y ∈ S (src e), y + shift e ∈ S (dst e))
    (hcover : ∀ g, ¬ (S g).Subsingleton → ∀ x ∈ S g,
      ∃ e ∈ edges, dst e = g ∧ ∃ y ∈ S (src e), y + shift e = x) :
    (S root).Finite ∧ (S root).ncard ≤ edges.card := by
  classical
  let embeds (g : Vertex) (t : ℕ) := ∀ y ∈ S g, y + t ∈ S root
  let boundary (e : Edge) (z : ℕ) :=
    (S (src e)).Subsingleton ∧ ¬ (S (dst e)).Subsingleton ∧
      ∃ y ∈ S (src e), ∃ t, embeds (dst e) t ∧ y + shift e + t = z
  have uniqueValue {e : Edge} {z z' : ℕ} (hz : boundary e z)
      (hz' : boundary e z') : z = z' := by
    obtain ⟨hs, hd, y, hy, t, ht, rfl⟩ := hz
    obtain ⟨_, _, y', hy', t', ht', rfl⟩ := hz'
    have equalShift : t = t' := by
      apply W69Rectangle.unique_translation hsidon hd
      · rintro _ ⟨u, hu, rfl⟩
        exact ht u hu
      · rintro _ ⟨u, hu, rfl⟩
        exact ht' u hu
    rw [hs hy hy', equalShift]
  have traceValue : ∀ n g, rank g = n → ¬ (S g).Subsingleton →
      ∀ x ∈ S g, ∀ t, embeds g t → ∃ e ∈ edges, boundary e (x + t) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro g hgn hg x hx t ht
      obtain ⟨e, he, rfl, y, hy, rfl⟩ := hcover g hg x hx
      by_cases hs : (S (src e)).Subsingleton
      · exact ⟨e, he, hs, hg, y, hy, t, ht, rfl⟩
      · have ht' : embeds (src e) (shift e + t) := by
          intro u hu
          simpa only [Nat.add_assoc] using ht (u + shift e) (hmap e he u hu)
        have hlt := (hrank e he).trans_le hgn.le
        simpa only [Nat.add_assoc] using
          ih (rank (src e)) hlt (src e) rfl hs y hy (shift e + t) ht'
  let repr (e : Edge) : ℕ := if h : ∃ z, boundary e z then h.choose else 0
  have sub : S root ⊆ (↑(edges.image repr) : Set ℕ) := by
    intro x hx
    have zeroShift : embeds root 0 := by
      intro y hy
      simpa only [Nat.add_zero] using hy
    obtain ⟨e, he, hz⟩ := traceValue (rank root) root rfl hroot x hx 0 zeroShift
    have hz' : boundary e x := by simpa only [Nat.add_zero] using hz
    have ex : ∃ z, boundary e z := ⟨x, hz'⟩
    have chosen : boundary e (repr e) := by
      simpa only [repr, dif_pos ex] using ex.choose_spec
    exact Finset.mem_image.mpr ⟨e, he, uniqueValue chosen hz'⟩
  refine ⟨(edges.image repr).finite_toSet.subset sub, ?_⟩
  calc
    (S root).ncard ≤ (↑(edges.image repr) : Set ℕ).ncard :=
      Set.ncard_le_ncard sub (edges.image repr).finite_toSet
    _ = (edges.image repr).card := Set.ncard_coe_finset _
    _ ≤ edges.card := Finset.card_image_le

end W69Circuit
