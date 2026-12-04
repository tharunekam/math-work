-- External type guards appended in each stage where applicable.
example : ∀ {d b g : _root_.Nat} {r : _root_.Rat}
    (hd : 2 ≤ d) (hg0 : 1 ≤ g) (hg3 : g ≤ 3)
    (h1 : 1 ≤ r) (h2 : r ≤ 125 / 64)
    (hF : ((2 : _root_.Rat)^d + 1) * r = 2^b * 5^g), b + 2*g = d :=
  @_root_.OMA.W35.w35_forest_budget_index

example : ∀ {d b : _root_.Nat} {r : _root_.Rat} (hb : b+2=d)
    (hF : ((2 : _root_.Rat)^d+1)*r = 2^b*5),
    r = 5*2^d / (4*((2 : _root_.Rat)^d+1)) :=
  @_root_.OMA.W35.w35_forest_ratio_one

example : ∀ {d b g : _root_.Nat} {r s M : _root_.Rat}
    (h2 : g = 2 ∨ g = 3) (hb : b+2*g=d) (hM : 0 < M)
    (hF : ((2 : _root_.Rat)^d+1)*r = 2^b*5^g)
    (hTotal : (M+1)*r*s = 125*M/64),
    (g=2 → s = 5*((2 : _root_.Rat)^d+1)*M/(4*(2^d)*(M+1))) ∧
    (g=3 → s = ((2 : _root_.Rat)^d+1)*M/(2^d*(M+1))) :=
  @_root_.OMA.W35.w35_forest_complement_ratios

example : ∀ {D M : _root_.Rat} (hD : 4 ≤ D) (hM : D^2 ≤ M),
    2*D/(2*D-1) < (D+1)*M/(D*(M+1)) :=
  @_root_.OMA.W35.w35_forest_tail_strict

example : ∀ {R : _root_.Finset _root_.Nat} {C : _root_.Nat}
    (hr : ∀ p ∈ R, _root_.Nat.Prime p ∧ p ≠ 2)
    (hd : (∏ p ∈ R, (p+1)) ∣ 2^C * ∏ p ∈ R, p)
    {p c : _root_.Nat} (hp : p ∈ R) (hc : _root_.Nat.Prime c) (hc2 : c ≠ 2) (hcd : c ∣ p+1), c ∈ R :=
  @_root_.OMA.W35.w35_closed_successor

example : ∀ {d : _root_.Nat} {R : _root_.Finset _root_.Nat}
    (hd : 2 ≤ d) (hr : ∀ p ∈ R, _root_.Nat.Prime p ∧ p ≠ 2)
    (hbig : ∀ p ∈ R, 2^d < p)
    (hc : ∀ p ∈ R, ∀ c : _root_.Nat, _root_.Nat.Prime c → c ≠ 2 → c ∣ p+1 → c ∈ R)
    (hu : ∀ c ∈ R, ∀ p ∈ R, ∀ q ∈ R, c ∣ p+1 → c ∣ q+1 → p=q)
    (hE1 : ¬ _root_.Nat.Prime (2^(d+1)-1)) (hE2 : ¬ _root_.Nat.Prime (2^(d+2)-1)),
    (∏ p ∈ R, (1+1/(p:_root_.Rat))) ≤ (3*(2:_root_.Rat)^d+2)/(3*(2:_root_.Rat)^d) :=
  @_root_.OMA.W35.w35_large_mersenne_tail

example : ∀ {d m C : _root_.Nat} {R : _root_.Finset _root_.Nat}
    (hd : 2 ≤ d) (hm : 2*d ≤ m) (hr : ∀ p ∈ R, _root_.Nat.Prime p ∧ p ≠ 2)
    (hdiv : (∏ p ∈ R, (p+1)) ∣ 2^C * ∏ p ∈ R, p)
    (hu : ∀ c ∈ R, ∀ p ∈ R, ∀ q ∈ R, c ∣ p+1 → c ∣ q+1 → p=q)
    (hE1 : ¬ _root_.Nat.Prime (2^(d+1)-1)) (hE2 : ¬ _root_.Nat.Prime (2^(d+2)-1))
    (hR : (∏ p ∈ R, (1+1/(p:_root_.Rat))) = ((2:_root_.Rat)^d+1)*2^m/(2^d*(2^m+1))), _root_.False :=
  @_root_.OMA.W35.w35_gamma3_tail_gap

example : ∀ {U B g : _root_.Nat} {A : _root_.Finset _root_.Nat}
    (hp : ∀ p ∈ A, _root_.Nat.Prime p ∧ p ≠ 2)
    (h : U * ∏ p ∈ A, (p+1) = 2^B * 5^g * ∏ p ∈ A, p),
    (U : _root_.Rat) * _root_.OMA.W35.HargraveGap.rho A = 2^B*5^g :=
  @_root_.OMA.W35.w35_seed_ratio

example : ∀ A : _root_.Finset _root_.Nat, 1 ≤ _root_.OMA.W35.HargraveGap.rho A :=
  @_root_.OMA.W35.w35_rho_one_le

example : ∀ {U V r s : _root_.Rat} {B C m g h : _root_.Nat}
    (hU : U*r=(2:_root_.Rat)^B*5^g) (hV : V*s=(2:_root_.Rat)^C*5^h)
    (hUV : U*V=2^m+1) (hBC : B+C+6=m) (hgh : g+h=3),
    ((2:_root_.Rat)^m+1)*r*s=125*2^m/64 :=
  @_root_.OMA.W35.w35_seed_ratios_joint

example : ∀ {d m : _root_.Nat} {P : _root_.Finset _root_.Nat}
    (hd : 40 ≤ d) (hm : 2*d ≤ m)
    (hP : ∀ p ∈ P, _root_.Nat.Prime p ∧ p ≠ 2) (hP5 : 5 ∉ P)
    (E : (2^m+1)*(1+5^4)*∏ p ∈ P, (p+1) = 2^(m+1)*5^4*∏ p ∈ P, p)
    (hUV : 2^d+1 ∣ 2^m+1) (h5U : 5 ∣ 2^d+1)
    (hE1 : ¬ _root_.Nat.Prime (2^(d+1)-1)) (hE2 : ¬ _root_.Nat.Prime (2^(d+2)-1)),
    _root_.False :=
  @_root_.OMA.W35.w35_common_forest_forbidden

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
