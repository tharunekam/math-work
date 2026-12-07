import Mathlib

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Erdos132.ModularObservers

private abbrev F := ZMod 370021
private instance primeModulus : Fact (Nat.Prime 370021) := ⟨by norm_num⟩
private def g : F := 249713

/-- Twice the cosine in the chosen split residue field, indexed by exponent. -/
private def cosineTable : Array Nat := #[
  2, 38040, 259488, 205284, 190709, 103371, 198985, 136453, 188568, 133182, 97201, 143026,
  193076, 291206, 334508, 110966, 352606, 130045, 118466, 200857, 288206, 173195, 195710, 182706,
  206108, 160666, 261696, 80211, 141599, 320073, 264337, 108753, 235024, 126826, 262239, 48595,
  36666, 116896, 144817, 219157, 14333, 337251, 15616, 181705, 50304, 3864, 37919, 93038,
  246757, 220535, 158552, 125266, 199671, 308528, 249392, 334775, 318893, 326523, 121120, 316827,
  23969, 102210, 233784, 326457, 285736, 74129, 21404, 87831, 150227, 312946, 1, 95115,
  109261, 117453, 169305, 29242, 283270, 180017, 324805, 30972, 73232, 196220, 71956, 334704,
  15615, 146212, 103214, 191538, 288816, 75591, 129654, 322681, 318974, 89668, 168189, 156802,
  211392, 268527, 125983, 352843, 250004, 259617, 90207, 9930, 225573, 0, 144448, 360091,
  279814, 110404, 120017, 17178, 244038, 101494, 158629, 213219, 201832, 280353, 51047, 47340,
  240367, 294430, 81205, 178483, 266807, 223809, 354406, 35317, 298065, 173801, 296789, 339049,
  45216, 190004, 86751, 340779, 200716, 252568, 260760, 274906, 370020, 57075, 219794, 282190,
  348617, 295892, 84285, 43564, 136237, 267811, 346052, 53194, 248901, 43498, 51128, 35246,
  120629, 61493, 170350, 244755, 211469, 149486, 123264, 276983, 332102, 366157, 319717, 188316,
  354405, 32770, 355688, 150864, 225204, 253125, 333355, 321426, 107782, 243195, 134997, 261268,
  105684, 49948, 228422, 289810, 108325, 209355, 163913, 187315, 174311, 196826, 81815, 169164,
  251555, 239976, 17415, 259055, 35513, 78815, 176945, 226995, 272820, 236839, 181453, 233568,
  171036, 266650, 179312, 164737, 110533, 331981, 370019, 331981, 110533, 164737, 179312, 266650,
  171036, 233568, 181453, 236839, 272820, 226995, 176945, 78815, 35513, 259055, 17415, 239976,
  251555, 169164, 81815, 196826, 174311, 187315, 163913, 209355, 108325, 289810, 228422, 49948,
  105684, 261268, 134997, 243195, 107782, 321426, 333355, 253125, 225204, 150864, 355688, 32770,
  354405, 188316, 319717, 366157, 332102, 276983, 123264, 149486, 211469, 244755, 170350, 61493,
  120629, 35246, 51128, 43498, 248901, 53194, 346052, 267811, 136237, 43564, 84285, 295892,
  348617, 282190, 219794, 57075, 370020, 274906, 260760, 252568, 200716, 340779, 86751, 190004,
  45216, 339049, 296789, 173801, 298065, 35317, 354406, 223809, 266807, 178483, 81205, 294430,
  240367, 47340, 51047, 280353, 201832, 213219, 158629, 101494, 244038, 17178, 120017, 110404,
  279814, 360091, 144448, 0, 225573, 9930, 90207, 259617, 250004, 352843, 125983, 268527,
  211392, 156802, 168189, 89668, 318974, 322681, 129654, 75591, 288816, 191538, 103214, 146212,
  15615, 334704, 71956, 196220, 73232, 30972, 324805, 180017, 283270, 29242, 169305, 117453,
  109261, 95115, 1, 312946, 150227, 87831, 21404, 74129, 285736, 326457, 233784, 102210,
  23969, 316827, 121120, 326523, 318893, 334775, 249392, 308528, 199671, 125266, 158552, 220535,
  246757, 93038, 37919, 3864, 50304, 181705, 15616, 337251, 14333, 219157, 144817, 116896,
  36666, 48595, 262239, 126826, 235024, 108753, 264337, 320073, 141599, 80211, 261696, 160666,
  206108, 182706, 195710, 173195, 288206, 200857, 118466, 130045, 352606, 110966, 334508, 291206,
  193076, 143026, 97201, 133182, 188568, 136453, 198985, 103371, 190709, 205284, 259488, 38040]

/-- A short bucket for each residue modulo 521. Every possible sine term has
a member in its bucket; a false result excludes a four-pin solution. -/
private def sineBuckets : Array (List Nat) := #[
  [0], [], [], [365745, 144320, 360014, 3], [], [], [], [],
  [], [], [], [350123], [208933], [330327], [], [],
  [], [], [], [], [130270], [], [], [368370],
  [], [], [], [72446], [], [], [325134, 102146], [255321],
  [], [114132, 314196], [226669], [], [30775], [], [], [146440, 164154],
  [], [], [], [], [], [199588, 157908, 117791], [], [],
  [], [], [], [], [], [217831], [89145], [66743],
  [303278], [280876], [152190], [], [], [], [], [],
  [], [], [252230, 170433, 212113], [], [], [], [], [],
  [223581, 205867], [], [], [339246], [], [143352], [55825, 255889], [],
  [114700], [44887, 267875], [], [], [297575], [], [], [],
  [1651], [], [], [239751], [], [], [], [],
  [], [], [39694], [161088], [19898], [], [], [],
  [], [], [], [], [225701, 10007, 370018, 4276], [], [], [],
  [], [], [], [], [], [], [], [],
  [], [], [], [], [], [], [321583], [325231],
  [], [], [], [], [231977], [], [43898], [275744],
  [], [], [], [], [], [], [48595], [],
  [], [], [], [], [], [354429], [181458, 76737], [92889],
  [], [], [], [86641], [], [], [], [],
  [], [106966], [], [], [], [], [], [],
  [], [], [], [], [], [], [222120], [75720],
  [91351], [], [], [235671, 317468], [49675], [], [], [],
  [], [], [340399], [], [], [348738], [58021, 360201, 49164], [],
  [], [], [302895], [], [259654], [], [], [244027],
  [], [327910], [266954], [], [322182], [], [315411], [],
  [], [], [], [134629], [], [], [], [],
  [], [205491, 126299], [], [112234], [97647, 89832], [], [], [316470],
  [], [], [], [], [], [], [1272], [52331],
  [287303], [247708], [], [], [], [], [212806, 322737], [],
  [], [], [], [28898], [3370], [], [], [],
  [], [], [367555, 298783], [], [], [], [136756], [],
  [120607], [], [108105], [], [71116], [], [], [],
  [23709], [279000], [361840], [], [104989], [], [37261], [],
  [192521], [], [], [], [], [284222], [], [19035, 132613],
  [], [], [], [], [97190], [152938], [225358, 116990], [],
  [], [49263, 329561], [], [], [], [], [125855], [],
  [283199], [], [146178, 121170], [], [133155], [68552], [], [],
  [329055], [188907, 51884], [], [112843], [], [267582], [], [],
  [], [297804, 293115], [93573], [], [], [], [276448], [72217, 76906],
  [], [], [], [102439], [], [257178], [], [181114, 318137],
  [40966], [], [], [301469], [236866], [], [223843, 248851], [],
  [86822], [], [244166], [], [], [], [], [40460, 320758],
  [], [], [253031, 144663], [217083], [272831], [], [], [],
  [], [237408, 350986], [], [85799], [], [], [], [],
  [177500], [], [332760], [], [265032], [], [8181], [91021],
  [346312], [], [], [], [298905], [], [261916], [],
  [249414], [], [233265], [], [], [], [2466, 71238], [],
  [], [], [], [], [366651], [341123], [], [],
  [], [], [47284, 157215], [], [], [], [], [122313],
  [82718], [317690], [368749], [], [], [], [], [],
  [], [53551], [], [], [280189, 272374], [257787], [], [164530, 243722],
  [], [], [], [], [], [235392], [], [],
  [], [], [54610], [], [47839], [], [103067], [42111],
  [], [125994], [], [], [110367], [], [67126], [],
  [], [], [320857, 312000, 9820], [21283], [], [], [29622], [],
  [], [], [], [], [320346], [52553, 134350], [], [],
  [278670], [294301], [147901], [], [], [], [], [],
  [], [], [], [], [], [], [], [263055],
  [], [], [], [], [], [283380], [], [],
  [], [277132], [293284, 188563], [15592], [], [], [], [],
  [], [], [321426], [], [], [], [], [],
  [], [94277], [326123], [], [138044], [], [], [],
  [], [44790], [48438], [], [], [], [], [],
  [], [], [], [], [], [], [], [],
  []]

private def cosine (a : Nat) : F := (cosineTable[a]?.getD 0 : Nat)
private def sine (v : Nat) : F := (g^140-g^280)*(g^v-g^(420-v))
private def hit (r : Nat) : Bool := (sineBuckets[r%521]?.getD []).contains r
private def passes (a b : Nat) : Bool :=
  ((a+b)%140 == 0) || (a%140 == b%140) || !(hit (cosine b-cosine a).val)

private theorem cosines_exact : ∀ a : Fin 420,
    cosine a.val = g^a.val + g^(420-a.val) := by decide +kernel

private theorem sines_complete : ∀ v : Fin 420, hit (sine v.val).val = true := by
  decide +kernel

private theorem primitive : IsPrimitiveRoot g 420 := by
  apply IsPrimitiveRoot.mk_of_lt g (by decide) (by decide +kernel)
  have test : ∀ k : Fin 420, 0 < k.val → g^k.val ≠ 1 := by decide +kernel
  exact fun l hl hlt => test ⟨l,hlt⟩ hl

private theorem rows_0 : ∀ i : Fin 20, ∀ b : Fin 420,
    passes (0*20+i.val) b.val = true := by decide +kernel

private theorem rows_1 : ∀ i : Fin 20, ∀ b : Fin 420,
    passes (1*20+i.val) b.val = true := by decide +kernel

private theorem rows_2 : ∀ i : Fin 20, ∀ b : Fin 420,
    passes (2*20+i.val) b.val = true := by decide +kernel

private theorem rows_3 : ∀ i : Fin 20, ∀ b : Fin 420,
    passes (3*20+i.val) b.val = true := by decide +kernel

private theorem rows_4 : ∀ i : Fin 20, ∀ b : Fin 420,
    passes (4*20+i.val) b.val = true := by decide +kernel

private theorem rows_5 : ∀ i : Fin 20, ∀ b : Fin 420,
    passes (5*20+i.val) b.val = true := by decide +kernel

private theorem rows_6 : ∀ i : Fin 20, ∀ b : Fin 420,
    passes (6*20+i.val) b.val = true := by decide +kernel

private theorem rows_7 : ∀ i : Fin 20, ∀ b : Fin 420,
    passes (7*20+i.val) b.val = true := by decide +kernel

private theorem rows_8 : ∀ i : Fin 20, ∀ b : Fin 420,
    passes (8*20+i.val) b.val = true := by decide +kernel

private theorem rows_9 : ∀ i : Fin 20, ∀ b : Fin 420,
    passes (9*20+i.val) b.val = true := by decide +kernel

private theorem rows_10 : ∀ i : Fin 20, ∀ b : Fin 420,
    passes (10*20+i.val) b.val = true := by decide +kernel

private theorem rows_11 : ∀ i : Fin 20, ∀ b : Fin 420,
    passes (11*20+i.val) b.val = true := by decide +kernel

private theorem rows_12 : ∀ i : Fin 20, ∀ b : Fin 420,
    passes (12*20+i.val) b.val = true := by decide +kernel

private theorem rows_13 : ∀ i : Fin 20, ∀ b : Fin 420,
    passes (13*20+i.val) b.val = true := by decide +kernel

private theorem rows_14 : ∀ i : Fin 20, ∀ b : Fin 420,
    passes (14*20+i.val) b.val = true := by decide +kernel

private theorem rows_15 : ∀ i : Fin 20, ∀ b : Fin 420,
    passes (15*20+i.val) b.val = true := by decide +kernel

private theorem rows_16 : ∀ i : Fin 20, ∀ b : Fin 420,
    passes (16*20+i.val) b.val = true := by decide +kernel

private theorem rows_17 : ∀ i : Fin 20, ∀ b : Fin 420,
    passes (17*20+i.val) b.val = true := by decide +kernel

private theorem rows_18 : ∀ i : Fin 20, ∀ b : Fin 420,
    passes (18*20+i.val) b.val = true := by decide +kernel

private theorem rows_19 : ∀ i : Fin 20, ∀ b : Fin 420,
    passes (19*20+i.val) b.val = true := by decide +kernel

private theorem rows_20 : ∀ i : Fin 20, ∀ b : Fin 420,
    passes (20*20+i.val) b.val = true := by decide +kernel

private theorem passes_all (a b : Fin 420) : passes a.val b.val = true := by
  have chunks (q : Fin 21) : ∀ i : Fin 20, ∀ j : Fin 420,
      passes (q.val*20+i.val) j.val = true := by
    fin_cases q <;> first
      | exact rows_0
      | exact rows_1
      | exact rows_2
      | exact rows_3
      | exact rows_4
      | exact rows_5
      | exact rows_6
      | exact rows_7
      | exact rows_8
      | exact rows_9
      | exact rows_10
      | exact rows_11
      | exact rows_12
      | exact rows_13
      | exact rows_14
      | exact rows_15
      | exact rows_16
      | exact rows_17
      | exact rows_18
      | exact rows_19
      | exact rows_20
  have h := chunks ⟨a.val/20, by have := a.isLt; omega⟩ ⟨a.val%20, by omega⟩ b
  change passes (a.val/20*20+a.val%20) b.val = true at h
  rwa [show a.val/20*20+a.val%20=a.val by omega] at h

open Polynomial

/-- Integral polynomial identities at a primitive complex root transfer to a
primitive root of the same order in the split prime field. -/
private theorem reduce_identity {K : Type*} [Field K] [CharZero K] {ζ : K}
    (root : IsPrimitiveRoot ζ 420) (P : ℤ[X]) (zero : aeval ζ P = 0) :
    aeval g P = 0 := by
  have hpos : 0 < 420 := by decide
  have div : cyclotomic 420 ℤ ∣ P := by
    rw [cyclotomic_eq_minpoly root hpos]
    exact minpoly.isIntegrallyClosed_dvd (root.isIntegral hpos) zero
  obtain ⟨Q,hQ⟩ := div
  have dies : aeval g (cyclotomic 420 ℤ) = 0 := by
    simpa [aeval_def, eval₂_eq_eval_map, IsRoot.def] using primitive.isRoot_cyclotomic hpos
  rw [hQ, map_mul, dies, zero_mul]

/-- The complete 420-grid alternative for the exponents, proved against the
actual characteristic-zero eight-term identity. -/
theorem exponent_alternative {K : Type*} [Field K] [CharZero K] {ζ : K}
    (root : IsPrimitiveRoot ζ 420) (a b v : Fin 420)
    (identity : ζ^a.val + ζ^(420-a.val) - (ζ^b.val + ζ^(420-b.val))
      + (ζ^140-ζ^280)*(ζ^v.val-ζ^(420-v.val)) = 0) :
    (a.val+b.val)%140 = 0 ∨ a.val%140 = b.val%140 := by
  let P : ℤ[X] := X^a.val + X^(420-a.val) - (X^b.val + X^(420-b.val))
    + (X^140-X^280)*(X^v.val-X^(420-v.val))
  have orig : aeval ζ P = 0 := by simpa [P] using identity
  have red := reduce_identity root P orig
  have eq : cosine b.val - cosine a.val = sine v.val := by
    rw [cosines_exact b, cosines_exact a]
    dsimp [sine]
    have rr : g^a.val + g^(420-a.val) - (g^b.val + g^(420-b.val))
      + (g^140-g^280)*(g^v.val-g^(420-v.val)) = 0 := by simpa [P] using red
    linear_combination -rr
  have test := passes_all a b
  by_contra! no
  obtain ⟨h1,h2⟩ := no
  have live := sines_complete v
  simp [passes, h1, h2, eq, live] at test

/-- Geometric form: the outer doubled-direction ratio or the quotient of the
two inner doubled-direction ratios has cube one. -/
theorem full_rank_chords {K : Type*} [Field K] [CharZero K] {ζ : K}
    (root : IsPrimitiveRoot ζ 420) (a b v : Fin 420)
    (identity : ζ^a.val + ζ^(420-a.val) - (ζ^b.val + ζ^(420-b.val))
      + (ζ^140-ζ^280)*(ζ^v.val-ζ^(420-v.val)) = 0) :
    (ζ^a.val*ζ^b.val)^3 = 1 ∨ (ζ^a.val)^3 = (ζ^b.val)^3 := by
  have cycle : (ζ^3)^140 = 1 := by rw [← pow_mul]; exact root.pow_eq_one
  have periodic (j : Nat) : (ζ^3)^j = (ζ^3)^(j%140) := by
    calc
      (ζ^3)^j = (ζ^3)^(j%140+140*(j/140)) := congrArg (fun k => (ζ^3)^k) (Nat.mod_add_div j 140).symm
      _ = (ζ^3)^(j%140) := by rw [pow_add, pow_mul, cycle, one_pow, mul_one]
  have commute (j : Nat) : (ζ^j)^3 = (ζ^3)^j := by rw [← pow_mul, ← pow_mul, Nat.mul_comm j 3]
  rcases exponent_alternative root a b v identity with sum | diff
  · left
    rw [mul_pow, commute, commute, ← pow_add, periodic, sum, pow_zero]
  · right
    rw [commute, commute, periodic a.val, periodic b.val, diff]

#print axioms exponent_alternative
#print axioms full_rank_chords

end Erdos132.ModularObservers
