-- External guard review artifact; appended after the original namespace closes.
example : ∀ {m U V : _root_.Nat} {P : _root_.Finset _root_.Nat}
    (hU : 0 < U) (hV : 0 < V) (hUV : U * V = 2 ^ m + 1) (h5U : 5 ∣ U)
    (hP : ∀ p ∈ P, _root_.Nat.Prime p ∧ p ≠ 2) (hP5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p),
    ∃ A R : _root_.Finset _root_.Nat, ∃ B C g h : _root_.Nat,
      A = _root_.OMA.W35.Forest7321.F ({2, 5} : _root_.Finset _root_.Nat) U ∧ R = _root_.OMA.W35.Forest7321.F ({2, 5} : _root_.Finset _root_.Nat) V ∧
      P = A ∪ (R ∪ ({313, 157, 79} : _root_.Finset _root_.Nat)) ∧
      _root_.Disjoint A R ∧ _root_.Disjoint A ({313, 157, 79} : _root_.Finset _root_.Nat) ∧
      _root_.Disjoint R ({313, 157, 79} : _root_.Finset _root_.Nat) ∧
      A ⊆ P ∧ R ⊆ P ∧
      _root_.OMA.W35.Forest7321.ForcedClosed ({2, 5} : _root_.Finset _root_.Nat) U A ∧ _root_.OMA.W35.Forest7321.ForcedClosed ({2, 5} : _root_.Finset _root_.Nat) V R ∧
      B + C + 6 = m ∧ g + h = 3 ∧ 1 ≤ g ∧ g ≤ 3 ∧
      U * ∏ p ∈ A, (p + 1) = 2 ^ B * 5 ^ g * ∏ p ∈ A, p ∧
      V * ∏ p ∈ R, (p + 1) = 2 ^ C * 5 ^ h * ∏ p ∈ R, p ∧
      (∏ p ∈ A, (p + 1)) ∣ 2 ^ B * 5 ^ g * ∏ p ∈ A, p ∧
      (∏ p ∈ R, (p + 1)) ∣ 2 ^ C * 5 ^ h * ∏ p ∈ R, p :=
  @_root_.OMA.W35.Forest7321.three_seed_partition

example : ∀ {U B g : _root_.Nat} {A : _root_.Finset _root_.Nat}
    (hodd : ¬ 2 ∣ U) (hlarge : 125 < U) (hg : g ≤ 3)
    (hA : U * ∏ p ∈ A, (p + 1) = 2 ^ B * 5 ^ g * ∏ p ∈ A, p), _root_.Finset.Nonempty A :=
  @_root_.OMA.W35.Forest7321.nonempty_of_large_odd_seed
