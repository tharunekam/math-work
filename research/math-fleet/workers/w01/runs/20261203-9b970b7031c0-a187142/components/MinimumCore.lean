import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Order.Lattice.Nat

namespace MinimumProbe
noncomputable def a (cfCard : ℕ → ℕ) (n : ℕ) : ℕ :=
  sInf {k : ℕ | 0 < k ∧ cfCard k = n}

def H1 (cfCard : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, 2 ≤ n → n ≤ 13 →
    ∃ p : ℕ, p.Prime ∧ (a cfCard n = p ∨ a cfCard n = 2 * p ∨ a cfCard n = 4 * p)
end MinimumProbe


namespace A187142Minimum


/-- Radicand k uses base-16 digit k. Each exact term count fits in one digit. -/
def count (k : ℕ) : ℕ :=
  if k ≤ 919 then (0xD67534839355A33332213444447644B45C44B68376555565639545667B64B45845867494754C22134855767666656855B47533446843B68677765695436B44433893822134646744756964955A5A644547534594B68736745765A38536432213445A4694897A546534745465534664346B66B538687586938221348456A6865647A54464867943956365857766963974934922134754B57547955664866B54839687555365A36663738332213444A47456744753643945935687845455A54576764622134A57957565855466747943445796546635659683A22134546A86664675544754936753853A66556337432213445A4474876736375693747575685373573362213484466454484555484396365545537476472213485665565454635573665473383593633221344474664473668463454694466575472213465875644484444385375453567372213474556456575563656735453343221344544465386593544565356382213464654545354373655454472213475574544463454383633221344464433663436464472213465644444375553362213444475543443543221344563343545362213464434335452213454453333221344343442213444352213433221332212210 / 16 ^ k) % 16 else 0

def firstWithCount (n : ℕ) : ℕ :=
  (#[0, 1, 2, 7, 14, 19, 61, 94, 151, 211, 436, 604, 844, 919] : Array ℕ)[n]?.getD 0

def primePart (n : ℕ) : ℕ :=
  (#[0, 0, 2, 7, 7, 19, 61, 47, 151, 211, 109, 151, 211, 919] : Array ℕ)[n]?.getD 0

def lowerBlock (b : ℕ) : Bool :=
  (List.range 8).all fun j =>
    decide (firstWithCount (count (8 * b + j)) ≤ 8 * b + j)

private theorem lowerBlock0 : lowerBlock 0 = true := by decide +kernel
private theorem lowerBlock1 : lowerBlock 1 = true := by decide +kernel
private theorem lowerBlock2 : lowerBlock 2 = true := by decide +kernel
private theorem lowerBlock3 : lowerBlock 3 = true := by decide +kernel
private theorem lowerBlock4 : lowerBlock 4 = true := by decide +kernel
private theorem lowerBlock5 : lowerBlock 5 = true := by decide +kernel
private theorem lowerBlock6 : lowerBlock 6 = true := by decide +kernel
private theorem lowerBlock7 : lowerBlock 7 = true := by decide +kernel
private theorem lowerBlock8 : lowerBlock 8 = true := by decide +kernel
private theorem lowerBlock9 : lowerBlock 9 = true := by decide +kernel
private theorem lowerBlock10 : lowerBlock 10 = true := by decide +kernel
private theorem lowerBlock11 : lowerBlock 11 = true := by decide +kernel
private theorem lowerBlock12 : lowerBlock 12 = true := by decide +kernel
private theorem lowerBlock13 : lowerBlock 13 = true := by decide +kernel
private theorem lowerBlock14 : lowerBlock 14 = true := by decide +kernel
private theorem lowerBlock15 : lowerBlock 15 = true := by decide +kernel
private theorem lowerBlock16 : lowerBlock 16 = true := by decide +kernel
private theorem lowerBlock17 : lowerBlock 17 = true := by decide +kernel
private theorem lowerBlock18 : lowerBlock 18 = true := by decide +kernel
private theorem lowerBlock19 : lowerBlock 19 = true := by decide +kernel
private theorem lowerBlock20 : lowerBlock 20 = true := by decide +kernel
private theorem lowerBlock21 : lowerBlock 21 = true := by decide +kernel
private theorem lowerBlock22 : lowerBlock 22 = true := by decide +kernel
private theorem lowerBlock23 : lowerBlock 23 = true := by decide +kernel
private theorem lowerBlock24 : lowerBlock 24 = true := by decide +kernel
private theorem lowerBlock25 : lowerBlock 25 = true := by decide +kernel
private theorem lowerBlock26 : lowerBlock 26 = true := by decide +kernel
private theorem lowerBlock27 : lowerBlock 27 = true := by decide +kernel
private theorem lowerBlock28 : lowerBlock 28 = true := by decide +kernel
private theorem lowerBlock29 : lowerBlock 29 = true := by decide +kernel
private theorem lowerBlock30 : lowerBlock 30 = true := by decide +kernel
private theorem lowerBlock31 : lowerBlock 31 = true := by decide +kernel
private theorem lowerBlock32 : lowerBlock 32 = true := by decide +kernel
private theorem lowerBlock33 : lowerBlock 33 = true := by decide +kernel
private theorem lowerBlock34 : lowerBlock 34 = true := by decide +kernel
private theorem lowerBlock35 : lowerBlock 35 = true := by decide +kernel
private theorem lowerBlock36 : lowerBlock 36 = true := by decide +kernel
private theorem lowerBlock37 : lowerBlock 37 = true := by decide +kernel
private theorem lowerBlock38 : lowerBlock 38 = true := by decide +kernel
private theorem lowerBlock39 : lowerBlock 39 = true := by decide +kernel
private theorem lowerBlock40 : lowerBlock 40 = true := by decide +kernel
private theorem lowerBlock41 : lowerBlock 41 = true := by decide +kernel
private theorem lowerBlock42 : lowerBlock 42 = true := by decide +kernel
private theorem lowerBlock43 : lowerBlock 43 = true := by decide +kernel
private theorem lowerBlock44 : lowerBlock 44 = true := by decide +kernel
private theorem lowerBlock45 : lowerBlock 45 = true := by decide +kernel
private theorem lowerBlock46 : lowerBlock 46 = true := by decide +kernel
private theorem lowerBlock47 : lowerBlock 47 = true := by decide +kernel
private theorem lowerBlock48 : lowerBlock 48 = true := by decide +kernel
private theorem lowerBlock49 : lowerBlock 49 = true := by decide +kernel
private theorem lowerBlock50 : lowerBlock 50 = true := by decide +kernel
private theorem lowerBlock51 : lowerBlock 51 = true := by decide +kernel
private theorem lowerBlock52 : lowerBlock 52 = true := by decide +kernel
private theorem lowerBlock53 : lowerBlock 53 = true := by decide +kernel
private theorem lowerBlock54 : lowerBlock 54 = true := by decide +kernel
private theorem lowerBlock55 : lowerBlock 55 = true := by decide +kernel
private theorem lowerBlock56 : lowerBlock 56 = true := by decide +kernel
private theorem lowerBlock57 : lowerBlock 57 = true := by decide +kernel
private theorem lowerBlock58 : lowerBlock 58 = true := by decide +kernel
private theorem lowerBlock59 : lowerBlock 59 = true := by decide +kernel
private theorem lowerBlock60 : lowerBlock 60 = true := by decide +kernel
private theorem lowerBlock61 : lowerBlock 61 = true := by decide +kernel
private theorem lowerBlock62 : lowerBlock 62 = true := by decide +kernel
private theorem lowerBlock63 : lowerBlock 63 = true := by decide +kernel
private theorem lowerBlock64 : lowerBlock 64 = true := by decide +kernel
private theorem lowerBlock65 : lowerBlock 65 = true := by decide +kernel
private theorem lowerBlock66 : lowerBlock 66 = true := by decide +kernel
private theorem lowerBlock67 : lowerBlock 67 = true := by decide +kernel
private theorem lowerBlock68 : lowerBlock 68 = true := by decide +kernel
private theorem lowerBlock69 : lowerBlock 69 = true := by decide +kernel
private theorem lowerBlock70 : lowerBlock 70 = true := by decide +kernel
private theorem lowerBlock71 : lowerBlock 71 = true := by decide +kernel
private theorem lowerBlock72 : lowerBlock 72 = true := by decide +kernel
private theorem lowerBlock73 : lowerBlock 73 = true := by decide +kernel
private theorem lowerBlock74 : lowerBlock 74 = true := by decide +kernel
private theorem lowerBlock75 : lowerBlock 75 = true := by decide +kernel
private theorem lowerBlock76 : lowerBlock 76 = true := by decide +kernel
private theorem lowerBlock77 : lowerBlock 77 = true := by decide +kernel
private theorem lowerBlock78 : lowerBlock 78 = true := by decide +kernel
private theorem lowerBlock79 : lowerBlock 79 = true := by decide +kernel
private theorem lowerBlock80 : lowerBlock 80 = true := by decide +kernel
private theorem lowerBlock81 : lowerBlock 81 = true := by decide +kernel
private theorem lowerBlock82 : lowerBlock 82 = true := by decide +kernel
private theorem lowerBlock83 : lowerBlock 83 = true := by decide +kernel
private theorem lowerBlock84 : lowerBlock 84 = true := by decide +kernel
private theorem lowerBlock85 : lowerBlock 85 = true := by decide +kernel
private theorem lowerBlock86 : lowerBlock 86 = true := by decide +kernel
private theorem lowerBlock87 : lowerBlock 87 = true := by decide +kernel
private theorem lowerBlock88 : lowerBlock 88 = true := by decide +kernel
private theorem lowerBlock89 : lowerBlock 89 = true := by decide +kernel
private theorem lowerBlock90 : lowerBlock 90 = true := by decide +kernel
private theorem lowerBlock91 : lowerBlock 91 = true := by decide +kernel
private theorem lowerBlock92 : lowerBlock 92 = true := by decide +kernel
private theorem lowerBlock93 : lowerBlock 93 = true := by decide +kernel
private theorem lowerBlock94 : lowerBlock 94 = true := by decide +kernel
private theorem lowerBlock95 : lowerBlock 95 = true := by decide +kernel
private theorem lowerBlock96 : lowerBlock 96 = true := by decide +kernel
private theorem lowerBlock97 : lowerBlock 97 = true := by decide +kernel
private theorem lowerBlock98 : lowerBlock 98 = true := by decide +kernel
private theorem lowerBlock99 : lowerBlock 99 = true := by decide +kernel
private theorem lowerBlock100 : lowerBlock 100 = true := by decide +kernel
private theorem lowerBlock101 : lowerBlock 101 = true := by decide +kernel
private theorem lowerBlock102 : lowerBlock 102 = true := by decide +kernel
private theorem lowerBlock103 : lowerBlock 103 = true := by decide +kernel
private theorem lowerBlock104 : lowerBlock 104 = true := by decide +kernel
private theorem lowerBlock105 : lowerBlock 105 = true := by decide +kernel
private theorem lowerBlock106 : lowerBlock 106 = true := by decide +kernel
private theorem lowerBlock107 : lowerBlock 107 = true := by decide +kernel
private theorem lowerBlock108 : lowerBlock 108 = true := by decide +kernel
private theorem lowerBlock109 : lowerBlock 109 = true := by decide +kernel
private theorem lowerBlock110 : lowerBlock 110 = true := by decide +kernel
private theorem lowerBlock111 : lowerBlock 111 = true := by decide +kernel
private theorem lowerBlock112 : lowerBlock 112 = true := by decide +kernel
private theorem lowerBlock113 : lowerBlock 113 = true := by decide +kernel
private theorem lowerBlock114 : lowerBlock 114 = true := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem checkedBlocks (b : ℕ) (hb : b < 115) : lowerBlock b = true := by
  interval_cases b
  · exact lowerBlock0
  · exact lowerBlock1
  · exact lowerBlock2
  · exact lowerBlock3
  · exact lowerBlock4
  · exact lowerBlock5
  · exact lowerBlock6
  · exact lowerBlock7
  · exact lowerBlock8
  · exact lowerBlock9
  · exact lowerBlock10
  · exact lowerBlock11
  · exact lowerBlock12
  · exact lowerBlock13
  · exact lowerBlock14
  · exact lowerBlock15
  · exact lowerBlock16
  · exact lowerBlock17
  · exact lowerBlock18
  · exact lowerBlock19
  · exact lowerBlock20
  · exact lowerBlock21
  · exact lowerBlock22
  · exact lowerBlock23
  · exact lowerBlock24
  · exact lowerBlock25
  · exact lowerBlock26
  · exact lowerBlock27
  · exact lowerBlock28
  · exact lowerBlock29
  · exact lowerBlock30
  · exact lowerBlock31
  · exact lowerBlock32
  · exact lowerBlock33
  · exact lowerBlock34
  · exact lowerBlock35
  · exact lowerBlock36
  · exact lowerBlock37
  · exact lowerBlock38
  · exact lowerBlock39
  · exact lowerBlock40
  · exact lowerBlock41
  · exact lowerBlock42
  · exact lowerBlock43
  · exact lowerBlock44
  · exact lowerBlock45
  · exact lowerBlock46
  · exact lowerBlock47
  · exact lowerBlock48
  · exact lowerBlock49
  · exact lowerBlock50
  · exact lowerBlock51
  · exact lowerBlock52
  · exact lowerBlock53
  · exact lowerBlock54
  · exact lowerBlock55
  · exact lowerBlock56
  · exact lowerBlock57
  · exact lowerBlock58
  · exact lowerBlock59
  · exact lowerBlock60
  · exact lowerBlock61
  · exact lowerBlock62
  · exact lowerBlock63
  · exact lowerBlock64
  · exact lowerBlock65
  · exact lowerBlock66
  · exact lowerBlock67
  · exact lowerBlock68
  · exact lowerBlock69
  · exact lowerBlock70
  · exact lowerBlock71
  · exact lowerBlock72
  · exact lowerBlock73
  · exact lowerBlock74
  · exact lowerBlock75
  · exact lowerBlock76
  · exact lowerBlock77
  · exact lowerBlock78
  · exact lowerBlock79
  · exact lowerBlock80
  · exact lowerBlock81
  · exact lowerBlock82
  · exact lowerBlock83
  · exact lowerBlock84
  · exact lowerBlock85
  · exact lowerBlock86
  · exact lowerBlock87
  · exact lowerBlock88
  · exact lowerBlock89
  · exact lowerBlock90
  · exact lowerBlock91
  · exact lowerBlock92
  · exact lowerBlock93
  · exact lowerBlock94
  · exact lowerBlock95
  · exact lowerBlock96
  · exact lowerBlock97
  · exact lowerBlock98
  · exact lowerBlock99
  · exact lowerBlock100
  · exact lowerBlock101
  · exact lowerBlock102
  · exact lowerBlock103
  · exact lowerBlock104
  · exact lowerBlock105
  · exact lowerBlock106
  · exact lowerBlock107
  · exact lowerBlock108
  · exact lowerBlock109
  · exact lowerBlock110
  · exact lowerBlock111
  · exact lowerBlock112
  · exact lowerBlock113
  · exact lowerBlock114

theorem lower_bounds (k : Fin 920) : firstWithCount (count k.val) ≤ k.val := by
  have h := checkedBlocks (k.val / 8) (by omega)
  simp only [lowerBlock, List.all_eq_true, List.mem_range] at h
  have hk := h (k.val % 8) (Nat.mod_lt _ (by decide))
  simpa only [Nat.div_add_mod, decide_eq_true_eq] using hk

set_option maxRecDepth 8192 in
theorem table_spec : ∀ n : Fin 14, 2 ≤ n.val →
    0 < firstWithCount n.val ∧ firstWithCount n.val ≤ 919 ∧
    count (firstWithCount n.val) = n.val ∧
    (primePart n.val).Prime ∧
    (firstWithCount n.val = primePart n.val ∨
     firstWithCount n.val = 2 * primePart n.val ∨
     firstWithCount n.val = 4 * primePart n.val) := by
  decide +kernel

/-- A bounded list of exact continued-fraction counts determines these infima in all of ℕ. -/
theorem finish (cfCard : ℕ → ℕ)
    (cards : ∀ k : ℕ, 1 ≤ k → k ≤ 919 → cfCard k = count k) :
    MinimumProbe.H1 cfCard := by
  intro n hn hlo
  obtain ⟨hpos, hbound, hhit, hp, hform⟩ :=
    table_spec ⟨n, by omega⟩ hn
  have hmin : MinimumProbe.a cfCard n = firstWithCount n := by
    unfold MinimumProbe.a
    apply IsLeast.csInf_eq
    constructor
    · exact ⟨hpos, (cards _ hpos hbound).trans hhit⟩
    · intro k hk
      obtain ⟨hkpos, hkcount⟩ := hk
      by_contra! hlt
      have hkbound : k ≤ 919 := (Nat.le_of_lt hlt).trans hbound
      have heq : count k = n := (cards k hkpos hkbound).symm.trans hkcount
      have hle := lower_bounds ⟨k, Nat.lt_succ_of_le hkbound⟩
      exact (not_lt_of_ge (by simpa only [heq] using hle)) hlt
  exact ⟨primePart n, hp, by simpa only [hmin] using hform⟩

end A187142Minimum

#print axioms A187142Minimum.finish
