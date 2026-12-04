-- Exact direct guards appended after the original namespace closes.
example : _root_.OMA.W35.HargraveGap.check _root_.OMA.W35.HargraveGap.cert [] 1 1 3 = true :=
  @_root_.OMA.W35.HargraveGap.cert_ok

example : ∀ Q : _root_.Finset _root_.Nat, _root_.OMA.W35.HargraveGap.Closed Q →
    _root_.OMA.W35.HargraveGap.rho Q ≠ 2 ∧
    (_root_.OMA.W35.HargraveGap.rho Q < 2 → 2 - _root_.OMA.W35.HargraveGap.rho Q > 1 / 17645000000) ∧
    (_root_.OMA.W35.HargraveGap.rho Q > 2 → _root_.OMA.W35.HargraveGap.rho Q - 2 ≥
      3279440713572311808638054941250 / 10889035739830310474041831533497555295967) :=
  @_root_.OMA.W35.HargraveGap.theoremA

example : ∀ {T : _root_.Finset _root_.Nat} {b : _root_.Nat} {D : _root_.Rat}
    (hT : ∀ p ∈ T, _root_.Nat.Prime p ∧ p ≠ 2) (h5 : 5 ∉ T)
    (hdiv : (∏ p ∈ T, (p + 1)) ∣ 2 ^ b * 5 * ∏ p ∈ T, p)
    (hD : (2 : _root_.Rat) ^ 40 ≤ D)
    (hrho : _root_.OMA.W35.HargraveGap.rho T = 5 * D / (4 * (D + 1))), _root_.False :=
  @_root_.OMA.W35.w35_gamma1_gap

example : ∀ {T : _root_.Finset _root_.Nat} {b : _root_.Nat} {D M : _root_.Rat}
    (hT : ∀ p ∈ T, _root_.Nat.Prime p ∧ p ≠ 2) (h5 : 5 ∉ T)
    (hdiv : (∏ p ∈ T, (p + 1)) ∣ 2 ^ b * 5 * ∏ p ∈ T, p)
    (hD : (2 : _root_.Rat) ^ 40 ≤ D) (hDM : D < M)
    (hrho : _root_.OMA.W35.HargraveGap.rho T = 5 * (D + 1) * M / (4 * D * (M + 1))),
    _root_.False :=
  @_root_.OMA.W35.w35_gamma2_gap
