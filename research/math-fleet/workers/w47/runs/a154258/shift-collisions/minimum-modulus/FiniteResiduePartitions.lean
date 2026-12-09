import FiniteCoverCertificates

namespace A154258.FiniteResiduePartitions

variable {ι κ : Type*} [DecidableEq ι]

/-- A complete residue-indexed partition identifies each residue class exactly. -/
theorem residue_class_eq_part
    (indices : Finset ι) (values : ι → Nat) (modulus : Nat)
    (residues : Finset Nat) (parts : Nat → Finset ι)
    (covered : indices ⊆ residues.biUnion parts)
    (inside : ∀ residue ∈ residues, parts residue ⊆ indices)
    (uniform : ∀ residue ∈ residues, ∀ index ∈ parts residue,
      values index % modulus = residue)
    (residue : Nat) (present : residue ∈ residues) :
    indices.filter (fun index => values index % modulus = residue) = parts residue := by
  ext index
  constructor
  · intro member
    obtain ⟨in_indices, value_eq⟩ := Finset.mem_filter.mp member
    obtain ⟨other, in_residues, in_part⟩ := Finset.mem_biUnion.mp (covered in_indices)
    have same_residue : other = residue :=
      (uniform other in_residues index in_part).symm.trans value_eq
    simpa only [same_residue] using in_part
  · intro member
    exact Finset.mem_filter.mpr
      ⟨inside residue present member, uniform residue present index member⟩

/-- Capture of large partition parts captures every large residue class. -/
theorem residue_class_captured [DecidableEq κ]
    (indices : Finset ι) (values : ι → Nat) (modulus : Nat)
    (residues : Finset Nat) (parts : Nat → Finset ι)
    (allowed : Finset κ) (mask : κ → Finset ι) (label : κ → Int)
    (covered : indices ⊆ residues.biUnion parts)
    (inside : ∀ residue ∈ residues, parts residue ⊆ indices)
    (uniform : ∀ residue ∈ residues, ∀ index ∈ parts residue,
      values index % modulus = residue)
    (captured : ∀ residue ∈ residues, 2 < (parts residue).card →
      ∃ choice ∈ allowed, label choice = (modulus : Int) ∧
        parts residue = mask choice)
    (residue : Nat)
    (large :
      2 < (indices.filter (fun index => values index % modulus = residue)).card) :
    ∃ choice ∈ allowed, label choice = (modulus : Int) ∧
      indices.filter (fun index => values index % modulus = residue) = mask choice := by
  obtain ⟨index, member⟩ := Finset.card_pos.mp (show
    0 < (indices.filter (fun index => values index % modulus = residue)).card by omega)
  obtain ⟨in_indices, value_eq⟩ := Finset.mem_filter.mp member
  obtain ⟨other, in_residues, in_part⟩ := Finset.mem_biUnion.mp (covered in_indices)
  have same_residue : other = residue :=
    (uniform other in_residues index in_part).symm.trans value_eq
  have present : residue ∈ residues := same_residue ▸ in_residues
  have exact_part := residue_class_eq_part indices values modulus residues parts
    covered inside uniform residue present
  have large_part : 2 < (parts residue).card := by
    rw [← exact_part]
    exact large
  obtain ⟨choice, permitted, correct_label, exact_mask⟩ :=
    captured residue present large_part
  exact ⟨choice, permitted, correct_label, exact_part.trans exact_mask⟩

#print axioms residue_class_eq_part
#print axioms residue_class_captured
end A154258.FiniteResiduePartitions
