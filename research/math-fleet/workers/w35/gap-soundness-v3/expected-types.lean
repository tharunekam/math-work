-- Each guarded statement preserves the explicit certificate validity or explicit TheoremA assumption.
example : ∀ (c : _root_.OMA.W35.HargraveGap.Cert) (rts : _root_.List _root_.Nat) (n d L : _root_.Nat),
    _root_.OMA.W35.HargraveGap.check c rts n d L = true →
    ∀ Q : _root_.Finset _root_.Nat, _root_.OMA.W35.HargraveGap.Closed Q →
      _root_.OMA.W35.HargraveGap.Inv Q L rts n d → _root_.OMA.W35.HargraveGap.Good Q :=
  @_root_.OMA.W35.HargraveGap.check_sound

example : ∀ {Q : _root_.Finset _root_.Nat} (h : _root_.OMA.W35.HargraveGap.Closed Q),
    _root_.OMA.W35.HargraveGap.Inv Q 3 [] 1 1 :=
  @_root_.OMA.W35.HargraveGap.inv0

example : ∀ (c : _root_.OMA.W35.HargraveGap.Cert) (hc : _root_.OMA.W35.HargraveGap.check c [] 1 1 3 = true),
    ∀ Q : _root_.Finset _root_.Nat, _root_.OMA.W35.HargraveGap.Closed Q →
    _root_.OMA.W35.HargraveGap.rho Q ≠ 2 ∧
    (_root_.OMA.W35.HargraveGap.rho Q < 2 → 2 - _root_.OMA.W35.HargraveGap.rho Q > 1 / 17645000000) ∧
    (_root_.OMA.W35.HargraveGap.rho Q > 2 → _root_.OMA.W35.HargraveGap.rho Q - 2 ≥
      3279440713572311808638054941250 / 10889035739830310474041831533497555295967) :=
  @_root_.OMA.W35.HargraveGap.theoremA_of_checked

example : ∀ {T : _root_.Finset _root_.Nat} {b : _root_.Nat} {D : _root_.Rat}
    (hT : ∀ p ∈ T, _root_.Nat.Prime p ∧ p ≠ 2) (h5 : 5 ∉ T)
    (hdiv : (∏ p ∈ T, (p + 1)) ∣ 2 ^ b * 5 * ∏ p ∈ T, p)
    (hD : (2 : _root_.Rat) ^ 40 ≤ D)
    (hrho : _root_.OMA.W35.HargraveGap.rho T = 5 * D / (4 * (D + 1)))
    (gap : _root_.OMA.W35.HargraveGap.TheoremA), _root_.False :=
  @_root_.OMA.W35.w35_gamma1_gap

example : ∀ {T : _root_.Finset _root_.Nat} {b : _root_.Nat} {D M : _root_.Rat}
    (hT : ∀ p ∈ T, _root_.Nat.Prime p ∧ p ≠ 2) (h5 : 5 ∉ T)
    (hdiv : (∏ p ∈ T, (p + 1)) ∣ 2 ^ b * 5 * ∏ p ∈ T, p)
    (hD : (2 : _root_.Rat) ^ 40 ≤ D) (hDM : D < M)
    (hrho : _root_.OMA.W35.HargraveGap.rho T = 5 * (D + 1) * M / (4 * D * (M + 1)))
    (gap : _root_.OMA.W35.HargraveGap.TheoremA),
    _root_.False :=
  @_root_.OMA.W35.w35_gamma2_gap

example : ∀ {T : _root_.Finset _root_.Nat} {b : _root_.Nat} {D : _root_.Rat}
    (hT : ∀ p ∈ T, _root_.Nat.Prime p ∧ p ≠ 2) (h5 : 5 ∉ T)
    (hdiv : (∏ p ∈ T, (p + 1)) ∣ 2 ^ b * 5 * ∏ p ∈ T, p)
    (hD : (2 : _root_.Rat) ^ 40 ≤ D)
    (hrho : _root_.OMA.W35.HargraveGap.rho T = 5 * D / (4 * (D + 1)))
    (c : _root_.OMA.W35.HargraveGap.Cert)
    (hc : _root_.OMA.W35.HargraveGap.check c [] 1 1 3 = true), _root_.False :=
  @_root_.OMA.W35.w35_gamma1_of_checked_cert

example : ∀ {T : _root_.Finset _root_.Nat} {b : _root_.Nat} {D M : _root_.Rat}
    (hT : ∀ p ∈ T, _root_.Nat.Prime p ∧ p ≠ 2) (h5 : 5 ∉ T)
    (hdiv : (∏ p ∈ T, (p + 1)) ∣ 2 ^ b * 5 * ∏ p ∈ T, p)
    (hD : (2 : _root_.Rat) ^ 40 ≤ D) (hDM : D < M)
    (hrho : _root_.OMA.W35.HargraveGap.rho T = 5 * (D + 1) * M / (4 * D * (M + 1)))
    (c : _root_.OMA.W35.HargraveGap.Cert)
    (hc : _root_.OMA.W35.HargraveGap.check c [] 1 1 3 = true), _root_.False :=
  @_root_.OMA.W35.w35_gamma2_of_checked_cert
