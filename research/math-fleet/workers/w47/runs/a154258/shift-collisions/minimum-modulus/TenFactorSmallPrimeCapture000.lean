import FiniteResiduePartitions
import TenFactorSampleValues
import TenFactorSmallPrimeEncoding

namespace A154258.TenFactorSmallPrimeCapture000

open TenFactorSampleValues TenFactorCertificate

set_option maxRecDepth 65000
set_option maxHeartbeats 0

private def codes5 : Array Nat := #[
  4101, 7, 5, 6, 4
]

def residues5 : Finset Nat := {0, 1, 2, 3, 4}

def code5 (residue : Nat) : Nat := (codes5[residue]?).getD 0

def parts5 (residue : Nat) : Finset Nat :=
  TenFactorSmallPrimeEncoding.part (code5 residue)

def choice5 (residue : Nat) : Nat :=
  TenFactorSmallPrimeEncoding.choice (code5 residue)

theorem partition5_checked :
    (Finset.range 255) ⊆ (residues5).biUnion parts5 ∧
    (∀ residue ∈ residues5,
      parts5 residue ⊆ Finset.range 255 ∧
      (∀ index ∈ parts5 residue, values index % 5 = residue) ∧
      (2 < (parts5 residue).card →
        choice5 residue ∈ Finset.range 5148 ∧
        labels (choice5 residue) = (5 : Int) ∧
        parts5 residue = masks (choice5 residue))) := by
  decide +kernel

theorem prime5_captured (residue : Nat)
    (large :
      2 < ((Finset.range 255).filter
        (fun index => values index % 5 = residue)).card) :
    ∃ choice ∈ Finset.range 5148, labels choice = (5 : Int) ∧
      (Finset.range 255).filter (fun index => values index % 5 = residue) =
        masks choice := by
  apply FiniteResiduePartitions.residue_class_captured
    (Finset.range 255) values 5 residues5 parts5
    (Finset.range 5148) masks labels partition5_checked.1
    (fun r hr => (partition5_checked.2 r hr).1)
    (fun r hr => (partition5_checked.2 r hr).2.1) ?_ residue large
  intro r member big
  obtain ⟨allowed, label, exact_mask⟩ :=
    (partition5_checked.2 r member).2.2 big
  exact ⟨choice5 r, allowed, label, exact_mask⟩

#print axioms partition5_checked
#print axioms prime5_captured

private def codes7 : Array Nat := #[
  9, 11, 8, 10, 0, 0, 12
]

def residues7 : Finset Nat := {0, 1, 2, 3, 6}

def code7 (residue : Nat) : Nat := (codes7[residue]?).getD 0

def parts7 (residue : Nat) : Finset Nat :=
  TenFactorSmallPrimeEncoding.part (code7 residue)

def choice7 (residue : Nat) : Nat :=
  TenFactorSmallPrimeEncoding.choice (code7 residue)

theorem partition7_checked :
    (Finset.range 255) ⊆ (residues7).biUnion parts7 ∧
    (∀ residue ∈ residues7,
      parts7 residue ⊆ Finset.range 255 ∧
      (∀ index ∈ parts7 residue, values index % 7 = residue) ∧
      (2 < (parts7 residue).card →
        choice7 residue ∈ Finset.range 5148 ∧
        labels (choice7 residue) = (7 : Int) ∧
        parts7 residue = masks (choice7 residue))) := by
  decide +kernel

theorem prime7_captured (residue : Nat)
    (large :
      2 < ((Finset.range 255).filter
        (fun index => values index % 7 = residue)).card) :
    ∃ choice ∈ Finset.range 5148, labels choice = (7 : Int) ∧
      (Finset.range 255).filter (fun index => values index % 7 = residue) =
        masks choice := by
  apply FiniteResiduePartitions.residue_class_captured
    (Finset.range 255) values 7 residues7 parts7
    (Finset.range 5148) masks labels partition7_checked.1
    (fun r hr => (partition7_checked.2 r hr).1)
    (fun r hr => (partition7_checked.2 r hr).2.1) ?_ residue large
  intro r member big
  obtain ⟨allowed, label, exact_mask⟩ :=
    (partition7_checked.2 r member).2.2 big
  exact ⟨choice7 r, allowed, label, exact_mask⟩

#print axioms partition7_checked
#print axioms prime7_captured

private def codes11 : Array Nat := #[
  16, 20, 21, 14, 17, 19, 15, 0, 4101, 13, 18
]

def residues11 : Finset Nat := {0, 1, 2, 3, 4, 5, 6, 8, 9, 10}

def code11 (residue : Nat) : Nat := (codes11[residue]?).getD 0

def parts11 (residue : Nat) : Finset Nat :=
  TenFactorSmallPrimeEncoding.part (code11 residue)

def choice11 (residue : Nat) : Nat :=
  TenFactorSmallPrimeEncoding.choice (code11 residue)

theorem partition11_checked :
    (Finset.range 255) ⊆ (residues11).biUnion parts11 ∧
    (∀ residue ∈ residues11,
      parts11 residue ⊆ Finset.range 255 ∧
      (∀ index ∈ parts11 residue, values index % 11 = residue) ∧
      (2 < (parts11 residue).card →
        choice11 residue ∈ Finset.range 5148 ∧
        labels (choice11 residue) = (11 : Int) ∧
        parts11 residue = masks (choice11 residue))) := by
  decide +kernel

theorem prime11_captured (residue : Nat)
    (large :
      2 < ((Finset.range 255).filter
        (fun index => values index % 11 = residue)).card) :
    ∃ choice ∈ Finset.range 5148, labels choice = (11 : Int) ∧
      (Finset.range 255).filter (fun index => values index % 11 = residue) =
        masks choice := by
  apply FiniteResiduePartitions.residue_class_captured
    (Finset.range 255) values 11 residues11 parts11
    (Finset.range 5148) masks labels partition11_checked.1
    (fun r hr => (partition11_checked.2 r hr).1)
    (fun r hr => (partition11_checked.2 r hr).2.1) ?_ residue large
  intro r member big
  obtain ⟨allowed, label, exact_mask⟩ :=
    (partition11_checked.2 r member).2.2 big
  exact ⟨choice11 r, allowed, label, exact_mask⟩

#print axioms partition11_checked
#print axioms prime11_captured

private def codes13 : Array Nat := #[
  0, 23, 31, 30, 24, 0, 29, 25, 0, 22, 26, 28, 27
]

def residues13 : Finset Nat := {1, 2, 3, 4, 6, 7, 9, 10, 11, 12}

def code13 (residue : Nat) : Nat := (codes13[residue]?).getD 0

def parts13 (residue : Nat) : Finset Nat :=
  TenFactorSmallPrimeEncoding.part (code13 residue)

def choice13 (residue : Nat) : Nat :=
  TenFactorSmallPrimeEncoding.choice (code13 residue)

theorem partition13_checked :
    (Finset.range 255) ⊆ (residues13).biUnion parts13 ∧
    (∀ residue ∈ residues13,
      parts13 residue ⊆ Finset.range 255 ∧
      (∀ index ∈ parts13 residue, values index % 13 = residue) ∧
      (2 < (parts13 residue).card →
        choice13 residue ∈ Finset.range 5148 ∧
        labels (choice13 residue) = (13 : Int) ∧
        parts13 residue = masks (choice13 residue))) := by
  decide +kernel

theorem prime13_captured (residue : Nat)
    (large :
      2 < ((Finset.range 255).filter
        (fun index => values index % 13 = residue)).card) :
    ∃ choice ∈ Finset.range 5148, labels choice = (13 : Int) ∧
      (Finset.range 255).filter (fun index => values index % 13 = residue) =
        masks choice := by
  apply FiniteResiduePartitions.residue_class_captured
    (Finset.range 255) values 13 residues13 parts13
    (Finset.range 5148) masks labels partition13_checked.1
    (fun r hr => (partition13_checked.2 r hr).1)
    (fun r hr => (partition13_checked.2 r hr).2.1) ?_ residue large
  intro r member big
  obtain ⟨allowed, label, exact_mask⟩ :=
    (partition13_checked.2 r member).2.2 big
  exact ⟨choice13 r, allowed, label, exact_mask⟩

#print axioms partition13_checked
#print axioms prime13_captured

private def codes17 : Array Nat := #[
  34, 43, 44, 38, 0, 35, 42, 0, 36, 32, 0, 37, 41, 4101, 33, 40, 39
]

def residues17 : Finset Nat := {0, 1, 2, 3, 5, 6, 8, 9, 11, 12, 13, 14, 15, 16}

def code17 (residue : Nat) : Nat := (codes17[residue]?).getD 0

def parts17 (residue : Nat) : Finset Nat :=
  TenFactorSmallPrimeEncoding.part (code17 residue)

def choice17 (residue : Nat) : Nat :=
  TenFactorSmallPrimeEncoding.choice (code17 residue)

theorem partition17_checked :
    (Finset.range 255) ⊆ (residues17).biUnion parts17 ∧
    (∀ residue ∈ residues17,
      parts17 residue ⊆ Finset.range 255 ∧
      (∀ index ∈ parts17 residue, values index % 17 = residue) ∧
      (2 < (parts17 residue).card →
        choice17 residue ∈ Finset.range 5148 ∧
        labels (choice17 residue) = (17 : Int) ∧
        parts17 residue = masks (choice17 residue))) := by
  decide +kernel

theorem prime17_captured (residue : Nat)
    (large :
      2 < ((Finset.range 255).filter
        (fun index => values index % 17 = residue)).card) :
    ∃ choice ∈ Finset.range 5148, labels choice = (17 : Int) ∧
      (Finset.range 255).filter (fun index => values index % 17 = residue) =
        masks choice := by
  apply FiniteResiduePartitions.residue_class_captured
    (Finset.range 255) values 17 residues17 parts17
    (Finset.range 5148) masks labels partition17_checked.1
    (fun r hr => (partition17_checked.2 r hr).1)
    (fun r hr => (partition17_checked.2 r hr).2.1) ?_ residue large
  intro r member big
  obtain ⟨allowed, label, exact_mask⟩ :=
    (partition17_checked.2 r member).2.2 big
  exact ⟨choice17 r, allowed, label, exact_mask⟩

#print axioms partition17_checked
#print axioms prime17_captured

private def codes19 : Array Nat := #[
  54, 51, 50, 48, 0, 53, 52, 0, 0, 45, 0, 49, 55, 0, 46, 0, 0, 47, 0
]

def residues19 : Finset Nat := {0, 1, 2, 3, 5, 6, 9, 11, 12, 14, 17}

def code19 (residue : Nat) : Nat := (codes19[residue]?).getD 0

def parts19 (residue : Nat) : Finset Nat :=
  TenFactorSmallPrimeEncoding.part (code19 residue)

def choice19 (residue : Nat) : Nat :=
  TenFactorSmallPrimeEncoding.choice (code19 residue)

theorem partition19_checked :
    (Finset.range 255) ⊆ (residues19).biUnion parts19 ∧
    (∀ residue ∈ residues19,
      parts19 residue ⊆ Finset.range 255 ∧
      (∀ index ∈ parts19 residue, values index % 19 = residue) ∧
      (2 < (parts19 residue).card →
        choice19 residue ∈ Finset.range 5148 ∧
        labels (choice19 residue) = (19 : Int) ∧
        parts19 residue = masks (choice19 residue))) := by
  decide +kernel

theorem prime19_captured (residue : Nat)
    (large :
      2 < ((Finset.range 255).filter
        (fun index => values index % 19 = residue)).card) :
    ∃ choice ∈ Finset.range 5148, labels choice = (19 : Int) ∧
      (Finset.range 255).filter (fun index => values index % 19 = residue) =
        masks choice := by
  apply FiniteResiduePartitions.residue_class_captured
    (Finset.range 255) values 19 residues19 parts19
    (Finset.range 5148) masks labels partition19_checked.1
    (fun r hr => (partition19_checked.2 r hr).1)
    (fun r hr => (partition19_checked.2 r hr).2.1) ?_ residue large
  intro r member big
  obtain ⟨allowed, label, exact_mask⟩ :=
    (partition19_checked.2 r member).2.2 big
  exact ⟨choice19 r, allowed, label, exact_mask⟩

#print axioms partition19_checked
#print axioms prime19_captured

private def codes23 : Array Nat := #[
  0, 69, 74, 73, 0, 64, 72, 60, 67, 56, 68, 63, 66, 61, 57, 62, 65, 58, 0, 0, 70, 71, 59
]

def residues23 : Finset Nat := {1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 20, 21, 22}

def code23 (residue : Nat) : Nat := (codes23[residue]?).getD 0

def parts23 (residue : Nat) : Finset Nat :=
  TenFactorSmallPrimeEncoding.part (code23 residue)

def choice23 (residue : Nat) : Nat :=
  TenFactorSmallPrimeEncoding.choice (code23 residue)

theorem partition23_checked :
    (Finset.range 255) ⊆ (residues23).biUnion parts23 ∧
    (∀ residue ∈ residues23,
      parts23 residue ⊆ Finset.range 255 ∧
      (∀ index ∈ parts23 residue, values index % 23 = residue) ∧
      (2 < (parts23 residue).card →
        choice23 residue ∈ Finset.range 5148 ∧
        labels (choice23 residue) = (23 : Int) ∧
        parts23 residue = masks (choice23 residue))) := by
  decide +kernel

theorem prime23_captured (residue : Nat)
    (large :
      2 < ((Finset.range 255).filter
        (fun index => values index % 23 = residue)).card) :
    ∃ choice ∈ Finset.range 5148, labels choice = (23 : Int) ∧
      (Finset.range 255).filter (fun index => values index % 23 = residue) =
        masks choice := by
  apply FiniteResiduePartitions.residue_class_captured
    (Finset.range 255) values 23 residues23 parts23
    (Finset.range 5148) masks labels partition23_checked.1
    (fun r hr => (partition23_checked.2 r hr).1)
    (fun r hr => (partition23_checked.2 r hr).2.1) ?_ residue large
  intro r member big
  obtain ⟨allowed, label, exact_mask⟩ :=
    (partition23_checked.2 r member).2.2 big
  exact ⟨choice23 r, allowed, label, exact_mask⟩

#print axioms partition23_checked
#print axioms prime23_captured

private def codes29 : Array Nat := #[
  0, 79, 88, 87, 0, 0, 86, 83, 80, 75, 0, 85, 0, 0, 76, 0, 0, 77, 0, 0, 0, 0, 78, 0, 0, 81, 82, 84, 0
]

def residues29 : Finset Nat := {1, 2, 3, 6, 7, 8, 9, 11, 14, 17, 22, 25, 26, 27}

def code29 (residue : Nat) : Nat := (codes29[residue]?).getD 0

def parts29 (residue : Nat) : Finset Nat :=
  TenFactorSmallPrimeEncoding.part (code29 residue)

def choice29 (residue : Nat) : Nat :=
  TenFactorSmallPrimeEncoding.choice (code29 residue)

theorem partition29_checked :
    (Finset.range 255) ⊆ (residues29).biUnion parts29 ∧
    (∀ residue ∈ residues29,
      parts29 residue ⊆ Finset.range 255 ∧
      (∀ index ∈ parts29 residue, values index % 29 = residue) ∧
      (2 < (parts29 residue).card →
        choice29 residue ∈ Finset.range 5148 ∧
        labels (choice29 residue) = (29 : Int) ∧
        parts29 residue = masks (choice29 residue))) := by
  decide +kernel

theorem prime29_captured (residue : Nat)
    (large :
      2 < ((Finset.range 255).filter
        (fun index => values index % 29 = residue)).card) :
    ∃ choice ∈ Finset.range 5148, labels choice = (29 : Int) ∧
      (Finset.range 255).filter (fun index => values index % 29 = residue) =
        masks choice := by
  apply FiniteResiduePartitions.residue_class_captured
    (Finset.range 255) values 29 residues29 parts29
    (Finset.range 5148) masks labels partition29_checked.1
    (fun r hr => (partition29_checked.2 r hr).1)
    (fun r hr => (partition29_checked.2 r hr).2.1) ?_ residue large
  intro r member big
  obtain ⟨allowed, label, exact_mask⟩ :=
    (partition29_checked.2 r member).2.2 big
  exact ⟨choice29 r, allowed, label, exact_mask⟩

#print axioms partition29_checked
#print axioms prime29_captured

private def codes31 : Array Nat := #[
  0, 112, 105, 98, 108, 106, 111, 0, 103, 89, 96, 0, 110, 100, 90, 0, 0, 91, 109, 99, 0, 101, 92, 107, 0, 97, 104, 102, 94, 95, 93
]

def residues31 : Finset Nat := {1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 13, 14, 17, 18, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30}

def code31 (residue : Nat) : Nat := (codes31[residue]?).getD 0

def parts31 (residue : Nat) : Finset Nat :=
  TenFactorSmallPrimeEncoding.part (code31 residue)

def choice31 (residue : Nat) : Nat :=
  TenFactorSmallPrimeEncoding.choice (code31 residue)

theorem partition31_checked :
    (Finset.range 255) ⊆ (residues31).biUnion parts31 ∧
    (∀ residue ∈ residues31,
      parts31 residue ⊆ Finset.range 255 ∧
      (∀ index ∈ parts31 residue, values index % 31 = residue) ∧
      (2 < (parts31 residue).card →
        choice31 residue ∈ Finset.range 5148 ∧
        labels (choice31 residue) = (31 : Int) ∧
        parts31 residue = masks (choice31 residue))) := by
  decide +kernel

theorem prime31_captured (residue : Nat)
    (large :
      2 < ((Finset.range 255).filter
        (fun index => values index % 31 = residue)).card) :
    ∃ choice ∈ Finset.range 5148, labels choice = (31 : Int) ∧
      (Finset.range 255).filter (fun index => values index % 31 = residue) =
        masks choice := by
  apply FiniteResiduePartitions.residue_class_captured
    (Finset.range 255) values 31 residues31 parts31
    (Finset.range 5148) masks labels partition31_checked.1
    (fun r hr => (partition31_checked.2 r hr).1)
    (fun r hr => (partition31_checked.2 r hr).2.1) ?_ residue large
  intro r member big
  obtain ⟨allowed, label, exact_mask⟩ :=
    (partition31_checked.2 r member).2.2 big
  exact ⟨choice31 r, allowed, label, exact_mask⟩

#print axioms partition31_checked
#print axioms prime31_captured

private def codes37 : Array Nat := #[
  0, 132, 130, 129, 0, 117, 133, 0, 135, 113, 128, 0, 0, 127, 114, 120, 0, 115, 0, 0, 126, 0, 116, 136, 134, 0, 0, 131, 121, 124, 4101, 125,
  118, 0, 122, 123, 119
]

def residues37 : Finset Nat := {1, 2, 3, 5, 6, 8, 9, 10, 13, 14, 15, 17, 20, 22, 23, 24, 27, 28, 29, 30, 31, 32, 34, 35, 36}

def code37 (residue : Nat) : Nat := (codes37[residue]?).getD 0

def parts37 (residue : Nat) : Finset Nat :=
  TenFactorSmallPrimeEncoding.part (code37 residue)

def choice37 (residue : Nat) : Nat :=
  TenFactorSmallPrimeEncoding.choice (code37 residue)

theorem partition37_checked :
    (Finset.range 255) ⊆ (residues37).biUnion parts37 ∧
    (∀ residue ∈ residues37,
      parts37 residue ⊆ Finset.range 255 ∧
      (∀ index ∈ parts37 residue, values index % 37 = residue) ∧
      (2 < (parts37 residue).card →
        choice37 residue ∈ Finset.range 5148 ∧
        labels (choice37 residue) = (37 : Int) ∧
        parts37 residue = masks (choice37 residue))) := by
  decide +kernel

theorem prime37_captured (residue : Nat)
    (large :
      2 < ((Finset.range 255).filter
        (fun index => values index % 37 = residue)).card) :
    ∃ choice ∈ Finset.range 5148, labels choice = (37 : Int) ∧
      (Finset.range 255).filter (fun index => values index % 37 = residue) =
        masks choice := by
  apply FiniteResiduePartitions.residue_class_captured
    (Finset.range 255) values 37 residues37 parts37
    (Finset.range 5148) masks labels partition37_checked.1
    (fun r hr => (partition37_checked.2 r hr).1)
    (fun r hr => (partition37_checked.2 r hr).2.1) ?_ residue large
  intro r member big
  obtain ⟨allowed, label, exact_mask⟩ :=
    (partition37_checked.2 r member).2.2 big
  exact ⟨choice37 r, allowed, label, exact_mask⟩

#print axioms partition37_checked
#print axioms prime37_captured

private def codes41 : Array Nat := #[
  150, 156, 154, 151, 0, 0, 146, 148, 0, 137, 152, 0, 144, 0, 138, 0, 155, 139, 142, 0, 0, 0, 140, 0, 0, 0, 145, 0, 0, 149, 141, 147,
  153, 143, 0, 0, 0, 0, 157, 0, 0
]

def residues41 : Finset Nat := {0, 1, 2, 3, 6, 7, 9, 10, 12, 14, 16, 17, 18, 22, 26, 29, 30, 31, 32, 33, 38}

def code41 (residue : Nat) : Nat := (codes41[residue]?).getD 0

def parts41 (residue : Nat) : Finset Nat :=
  TenFactorSmallPrimeEncoding.part (code41 residue)

def choice41 (residue : Nat) : Nat :=
  TenFactorSmallPrimeEncoding.choice (code41 residue)

theorem partition41_checked :
    (Finset.range 255) ⊆ (residues41).biUnion parts41 ∧
    (∀ residue ∈ residues41,
      parts41 residue ⊆ Finset.range 255 ∧
      (∀ index ∈ parts41 residue, values index % 41 = residue) ∧
      (2 < (parts41 residue).card →
        choice41 residue ∈ Finset.range 5148 ∧
        labels (choice41 residue) = (41 : Int) ∧
        parts41 residue = masks (choice41 residue))) := by
  decide +kernel

theorem prime41_captured (residue : Nat)
    (large :
      2 < ((Finset.range 255).filter
        (fun index => values index % 41 = residue)).card) :
    ∃ choice ∈ Finset.range 5148, labels choice = (41 : Int) ∧
      (Finset.range 255).filter (fun index => values index % 41 = residue) =
        masks choice := by
  apply FiniteResiduePartitions.residue_class_captured
    (Finset.range 255) values 41 residues41 parts41
    (Finset.range 5148) masks labels partition41_checked.1
    (fun r hr => (partition41_checked.2 r hr).1)
    (fun r hr => (partition41_checked.2 r hr).2.1) ?_ residue large
  intro r member big
  obtain ⟨allowed, label, exact_mask⟩ :=
    (partition41_checked.2 r member).2.2 big
  exact ⟨choice41 r, allowed, label, exact_mask⟩

#print axioms partition41_checked
#print axioms prime41_captured

private def codes43 : Array Nat := #[
  165, 167, 179, 178, 185, 183, 180, 0, 174, 158, 0, 27989, 177, 172, 159, 164, 162, 160, 29009, 166, 0, 169, 161, 176, 163, 168, 0, 0, 181, 171, 4101, 0,
  0, 170, 182, 0, 0, 0, 184, 175, 0, 0, 173
]

def residues43 : Finset Nat := {0, 1, 2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 25, 28, 29, 30, 33, 34, 38, 39, 42}

def code43 (residue : Nat) : Nat := (codes43[residue]?).getD 0

def parts43 (residue : Nat) : Finset Nat :=
  TenFactorSmallPrimeEncoding.part (code43 residue)

def choice43 (residue : Nat) : Nat :=
  TenFactorSmallPrimeEncoding.choice (code43 residue)

theorem partition43_checked :
    (Finset.range 255) ⊆ (residues43).biUnion parts43 ∧
    (∀ residue ∈ residues43,
      parts43 residue ⊆ Finset.range 255 ∧
      (∀ index ∈ parts43 residue, values index % 43 = residue) ∧
      (2 < (parts43 residue).card →
        choice43 residue ∈ Finset.range 5148 ∧
        labels (choice43 residue) = (43 : Int) ∧
        parts43 residue = masks (choice43 residue))) := by
  decide +kernel

theorem prime43_captured (residue : Nat)
    (large :
      2 < ((Finset.range 255).filter
        (fun index => values index % 43 = residue)).card) :
    ∃ choice ∈ Finset.range 5148, labels choice = (43 : Int) ∧
      (Finset.range 255).filter (fun index => values index % 43 = residue) =
        masks choice := by
  apply FiniteResiduePartitions.residue_class_captured
    (Finset.range 255) values 43 residues43 parts43
    (Finset.range 5148) masks labels partition43_checked.1
    (fun r hr => (partition43_checked.2 r hr).1)
    (fun r hr => (partition43_checked.2 r hr).2.1) ?_ residue large
  intro r member big
  obtain ⟨allowed, label, exact_mask⟩ :=
    (partition43_checked.2 r member).2.2 big
  exact ⟨choice43 r, allowed, label, exact_mask⟩

#print axioms partition43_checked
#print axioms prime43_captured

private def codes47 : Array Nat := #[
  0, 201, 202, 200, 203, 0, 199, 0, 0, 186, 0, 0, 190, 0, 187, 194, 195, 188, 0, 0, 196, 0, 189, 192, 0, 0, 191, 193, 0, 0, 4101, 0,
  0, 0, 0, 0, 0, 0, 198, 0, 0, 0, 0, 197, 0, 0, 0
]

def residues47 : Finset Nat := {1, 2, 3, 4, 6, 9, 12, 14, 15, 16, 17, 20, 22, 23, 26, 27, 30, 38, 43}

def code47 (residue : Nat) : Nat := (codes47[residue]?).getD 0

def parts47 (residue : Nat) : Finset Nat :=
  TenFactorSmallPrimeEncoding.part (code47 residue)

def choice47 (residue : Nat) : Nat :=
  TenFactorSmallPrimeEncoding.choice (code47 residue)

theorem partition47_checked :
    (Finset.range 255) ⊆ (residues47).biUnion parts47 ∧
    (∀ residue ∈ residues47,
      parts47 residue ⊆ Finset.range 255 ∧
      (∀ index ∈ parts47 residue, values index % 47 = residue) ∧
      (2 < (parts47 residue).card →
        choice47 residue ∈ Finset.range 5148 ∧
        labels (choice47 residue) = (47 : Int) ∧
        parts47 residue = masks (choice47 residue))) := by
  decide +kernel

theorem prime47_captured (residue : Nat)
    (large :
      2 < ((Finset.range 255).filter
        (fun index => values index % 47 = residue)).card) :
    ∃ choice ∈ Finset.range 5148, labels choice = (47 : Int) ∧
      (Finset.range 255).filter (fun index => values index % 47 = residue) =
        masks choice := by
  apply FiniteResiduePartitions.residue_class_captured
    (Finset.range 255) values 47 residues47 parts47
    (Finset.range 5148) masks labels partition47_checked.1
    (fun r hr => (partition47_checked.2 r hr).1)
    (fun r hr => (partition47_checked.2 r hr).2.1) ?_ residue large
  intro r member big
  obtain ⟨allowed, label, exact_mask⟩ :=
    (partition47_checked.2 r member).2.2 big
  exact ⟨choice47 r, allowed, label, exact_mask⟩

#print axioms partition47_checked
#print axioms prime47_captured

private def codes53 : Array Nat := #[
  0, 217, 228, 227, 0, 0, 208, 225, 230, 204, 219, 215, 0, 0, 205, 0, 222, 206, 0, 0, 0, 221, 207, 0, 233, 0, 0, 0, 0, 223, 4101, 210,
  231, 0, 0, 0, 218, 232, 0, 226, 0, 0, 224, 229, 212, 220, 211, 209, 0, 0, 213, 214, 216
]

def residues53 : Finset Nat := {1, 2, 3, 6, 7, 8, 9, 10, 11, 14, 16, 17, 21, 22, 24, 29, 30, 31, 32, 36, 37, 39, 42, 43, 44, 45, 46, 47, 50, 51, 52}

def code53 (residue : Nat) : Nat := (codes53[residue]?).getD 0

def parts53 (residue : Nat) : Finset Nat :=
  TenFactorSmallPrimeEncoding.part (code53 residue)

def choice53 (residue : Nat) : Nat :=
  TenFactorSmallPrimeEncoding.choice (code53 residue)

theorem partition53_checked :
    (Finset.range 255) ⊆ (residues53).biUnion parts53 ∧
    (∀ residue ∈ residues53,
      parts53 residue ⊆ Finset.range 255 ∧
      (∀ index ∈ parts53 residue, values index % 53 = residue) ∧
      (2 < (parts53 residue).card →
        choice53 residue ∈ Finset.range 5148 ∧
        labels (choice53 residue) = (53 : Int) ∧
        parts53 residue = masks (choice53 residue))) := by
  decide +kernel

theorem prime53_captured (residue : Nat)
    (large :
      2 < ((Finset.range 255).filter
        (fun index => values index % 53 = residue)).card) :
    ∃ choice ∈ Finset.range 5148, labels choice = (53 : Int) ∧
      (Finset.range 255).filter (fun index => values index % 53 = residue) =
        masks choice := by
  apply FiniteResiduePartitions.residue_class_captured
    (Finset.range 255) values 53 residues53 parts53
    (Finset.range 5148) masks labels partition53_checked.1
    (fun r hr => (partition53_checked.2 r hr).1)
    (fun r hr => (partition53_checked.2 r hr).2.1) ?_ residue large
  intro r member big
  obtain ⟨allowed, label, exact_mask⟩ :=
    (partition53_checked.2 r member).2.2 big
  exact ⟨choice53 r, allowed, label, exact_mask⟩

#print axioms partition53_checked
#print axioms prime53_captured

private def codes59 : Array Nat := #[
  238, 280, 275, 279, 273, 248, 278, 257, 242, 234, 245, 264, 274, 263, 235, 0, 272, 236, 50485, 0, 243, 255, 237, 256, 265, 46405, 0, 250, 260, 0, 4101, 249,
  259, 36205, 48445, 239, 252, 266, 254, 241, 0, 0, 271, 277, 0, 246, 244, 253, 240, 262, 258, 247, 251, 270, 261, 276, 267, 268, 269
]

def residues59 : Finset Nat := {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 20, 21, 22, 23, 24, 25, 27, 28, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 42, 43, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58}

def code59 (residue : Nat) : Nat := (codes59[residue]?).getD 0

def parts59 (residue : Nat) : Finset Nat :=
  TenFactorSmallPrimeEncoding.part (code59 residue)

def choice59 (residue : Nat) : Nat :=
  TenFactorSmallPrimeEncoding.choice (code59 residue)

theorem partition59_checked :
    (Finset.range 255) ⊆ (residues59).biUnion parts59 ∧
    (∀ residue ∈ residues59,
      parts59 residue ⊆ Finset.range 255 ∧
      (∀ index ∈ parts59 residue, values index % 59 = residue) ∧
      (2 < (parts59 residue).card →
        choice59 residue ∈ Finset.range 5148 ∧
        labels (choice59 residue) = (59 : Int) ∧
        parts59 residue = masks (choice59 residue))) := by
  decide +kernel

theorem prime59_captured (residue : Nat)
    (large :
      2 < ((Finset.range 255).filter
        (fun index => values index % 59 = residue)).card) :
    ∃ choice ∈ Finset.range 5148, labels choice = (59 : Int) ∧
      (Finset.range 255).filter (fun index => values index % 59 = residue) =
        masks choice := by
  apply FiniteResiduePartitions.residue_class_captured
    (Finset.range 255) values 59 residues59 parts59
    (Finset.range 5148) masks labels partition59_checked.1
    (fun r hr => (partition59_checked.2 r hr).1)
    (fun r hr => (partition59_checked.2 r hr).2.1) ?_ residue large
  intro r member big
  obtain ⟨allowed, label, exact_mask⟩ :=
    (partition59_checked.2 r member).2.2 big
  exact ⟨choice59 r, allowed, label, exact_mask⟩

#print axioms partition59_checked
#print axioms prime59_captured

private def codes61 : Array Nat := #[
  0, 304, 298, 303, 0, 0, 302, 0, 289, 281, 0, 0, 0, 0, 282, 0, 0, 283, 291, 0, 0, 0, 284, 0, 0, 299, 0, 0, 0, 0, 285, 287,
  0, 0, 0, 0, 288, 0, 0, 297, 0, 0, 0, 301, 292, 0, 0, 290, 0, 0, 0, 0, 296, 300, 0, 293, 0, 0, 294, 286, 295
]

def residues61 : Finset Nat := {1, 2, 3, 6, 8, 9, 14, 17, 18, 22, 25, 30, 31, 36, 39, 43, 44, 47, 52, 53, 55, 58, 59, 60}

def code61 (residue : Nat) : Nat := (codes61[residue]?).getD 0

def parts61 (residue : Nat) : Finset Nat :=
  TenFactorSmallPrimeEncoding.part (code61 residue)

def choice61 (residue : Nat) : Nat :=
  TenFactorSmallPrimeEncoding.choice (code61 residue)

theorem partition61_checked :
    (Finset.range 255) ⊆ (residues61).biUnion parts61 ∧
    (∀ residue ∈ residues61,
      parts61 residue ⊆ Finset.range 255 ∧
      (∀ index ∈ parts61 residue, values index % 61 = residue) ∧
      (2 < (parts61 residue).card →
        choice61 residue ∈ Finset.range 5148 ∧
        labels (choice61 residue) = (61 : Int) ∧
        parts61 residue = masks (choice61 residue))) := by
  decide +kernel

theorem prime61_captured (residue : Nat)
    (large :
      2 < ((Finset.range 255).filter
        (fun index => values index % 61 = residue)).card) :
    ∃ choice ∈ Finset.range 5148, labels choice = (61 : Int) ∧
      (Finset.range 255).filter (fun index => values index % 61 = residue) =
        masks choice := by
  apply FiniteResiduePartitions.residue_class_captured
    (Finset.range 255) values 61 residues61 parts61
    (Finset.range 5148) masks labels partition61_checked.1
    (fun r hr => (partition61_checked.2 r hr).1)
    (fun r hr => (partition61_checked.2 r hr).2.1) ?_ residue large
  intro r member big
  obtain ⟨allowed, label, exact_mask⟩ :=
    (partition61_checked.2 r member).2.2 big
  exact ⟨choice61 r, allowed, label, exact_mask⟩

#print axioms partition61_checked
#print axioms prime61_captured

private def codes67 : Array Nat := #[
  312, 346, 353, 333, 318, 0, 314, 342, 326, 305, 0, 350, 347, 56645, 306, 0, 67865, 307, 349, 311, 334, 324, 308, 338, 332, 336, 351, 321, 47695, 48210, 309, 52565,
  339, 44405, 0, 340, 0, 315, 335, 337, 317, 343, 352, 48980, 47182, 327, 313, 344, 325, 341, 331, 41345, 0, 320, 0, 348, 345, 4105, 328, 310, 322, 323, 60725, 319,
  329, 330, 316
]

def residues67 : Finset Nat := {0, 1, 2, 3, 4, 6, 7, 8, 9, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 35, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 53, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66}

def code67 (residue : Nat) : Nat := (codes67[residue]?).getD 0

def parts67 (residue : Nat) : Finset Nat :=
  TenFactorSmallPrimeEncoding.part (code67 residue)

def choice67 (residue : Nat) : Nat :=
  TenFactorSmallPrimeEncoding.choice (code67 residue)

theorem partition67_checked :
    (Finset.range 255) ⊆ (residues67).biUnion parts67 ∧
    (∀ residue ∈ residues67,
      parts67 residue ⊆ Finset.range 255 ∧
      (∀ index ∈ parts67 residue, values index % 67 = residue) ∧
      (2 < (parts67 residue).card →
        choice67 residue ∈ Finset.range 5148 ∧
        labels (choice67 residue) = (67 : Int) ∧
        parts67 residue = masks (choice67 residue))) := by
  decide +kernel

theorem prime67_captured (residue : Nat)
    (large :
      2 < ((Finset.range 255).filter
        (fun index => values index % 67 = residue)).card) :
    ∃ choice ∈ Finset.range 5148, labels choice = (67 : Int) ∧
      (Finset.range 255).filter (fun index => values index % 67 = residue) =
        masks choice := by
  apply FiniteResiduePartitions.residue_class_captured
    (Finset.range 255) values 67 residues67 parts67
    (Finset.range 5148) masks labels partition67_checked.1
    (fun r hr => (partition67_checked.2 r hr).1)
    (fun r hr => (partition67_checked.2 r hr).2.1) ?_ residue large
  intro r member big
  obtain ⟨allowed, label, exact_mask⟩ :=
    (partition67_checked.2 r member).2.2 big
  exact ⟨choice67 r, allowed, label, exact_mask⟩

#print axioms partition67_checked
#print axioms prime67_captured

def primes : Finset Nat := {5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67}

theorem captured (prime : Nat) (member : prime ∈ primes) (residue : Nat)
    (large :
      2 < ((Finset.range 255).filter
        (fun index => values index % prime = residue)).card) :
    ∃ choice ∈ Finset.range 5148, labels choice = (prime : Int) ∧
      (Finset.range 255).filter (fun index => values index % prime = residue) =
        masks choice := by
  simp only [primes, Finset.mem_insert, Finset.mem_singleton] at member
  rcases member with h5 | h7 | h11 | h13 | h17 | h19 | h23 | h29 | h31 | h37 | h41 | h43 | h47 | h53 | h59 | h61 | h67
  · subst prime
    exact prime5_captured residue large
  · subst prime
    exact prime7_captured residue large
  · subst prime
    exact prime11_captured residue large
  · subst prime
    exact prime13_captured residue large
  · subst prime
    exact prime17_captured residue large
  · subst prime
    exact prime19_captured residue large
  · subst prime
    exact prime23_captured residue large
  · subst prime
    exact prime29_captured residue large
  · subst prime
    exact prime31_captured residue large
  · subst prime
    exact prime37_captured residue large
  · subst prime
    exact prime41_captured residue large
  · subst prime
    exact prime43_captured residue large
  · subst prime
    exact prime47_captured residue large
  · subst prime
    exact prime53_captured residue large
  · subst prime
    exact prime59_captured residue large
  · subst prime
    exact prime61_captured residue large
  · subst prime
    exact prime67_captured residue large

#print axioms captured
end A154258.TenFactorSmallPrimeCapture000
