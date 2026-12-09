import Init

/-! Exact binary-exponent cutoffs for the two-forest allocation of ten forced primes. -/
namespace Repeated41DyadicCutoff

/-- The ordinary components that can be placed on either side. -/
def left (g7 g163 g3361 g8191 : Bool) : List Nat :=
  (if g7 then [7,13,127,3301] else []) ++ (if g163 then [163,1303] else []) ++
  (if g3361 then [3361] else []) ++ (if g8191 then [8191] else [])

/-- The binary component contains 3 and 5 together with the complementary allocation. -/
def right (g7 g163 g3361 g8191 : Bool) : List Nat :=
  [3,5] ++ left (!g7) (!g163) (!g3361) (!g8191)

def numerator (xs : List Nat) : Nat := (xs.map (fun p => p+1)).prod

/-- The two-adic valuation on positive naturals, extended by zero at zero. -/
def v2 (n : Nat) : Nat := (n.gcd (2^n.log2)).log2

def bits (xs : List Nat) : Nat := (xs.map (fun p => v2 (p+1))).sum

structure Row where
  ln : Nat
  ld : Nat
  rn : Nat
  rd : Nat
  charge : Nat
deriving DecidableEq

def data (g7 g163 g3361 g8191 : Bool) : Row :=
  let l := left g7 g163 g3361 g8191
  let r := right g7 g163 g3361 g8191
  ⟨numerator l, l.prod, numerator r, r.prod, bits r⟩

/-- Products and complement charges, validated by row_mem for all sixteen assignments. -/
def rows : List Row := [
  ⟨1,1,6691529472590135427072,3345949293974507428845,34⟩,
  ⟨8192,8191,816837093822038016,408490940541387795,21⟩,
  ⟨3362,3361,1990341901424787456,995521955957901645,33⟩,
  ⟨27541504,27529951,242961657888768,121538512508595,20⟩,
  ⟨213856,212389,31289884186509312,15753872818152105,29⟩,
  ⟨1751908352,1739678299,3819565940736,1923314957655,16⟩,
  ⟨718983872,713839429,9306925694976,4687257607305,28⟩,
  ⟨5889915879424,5847058762939,1136099328,572244855,15⟩,
  ⟨47337472,38149657,141357981106176,87705881444085,22⟩,
  ⟨387788570624,312483840487,17255612928,10707591435,9⟩,
  ⟨159148580864,128220997177,42045800448,26095174485,21⟩,
  ⟨1303745174437888,1050258187876807,5132544,3185835,8⟩,
  ⟨10123402412032,8102567500573,660996096,412949265,17⟩,
  ⟨82930912559366144,66368130397193443,80688,50415,4⟩,
  ⟨34034878909251584,27232729369425853,196608,122865,16⟩,
  ⟨278813728024588976128,223063286264967161923,24,15,3⟩]

theorem row_mem (w x y z : Bool) : data w x y z ∈ rows := by
  cases w <;> cases x <;> cases y <;> cases z <;> decide +kernel

theorem row_bounds {R : Row} (h : R ∈ rows) :
    R.ld ≤ R.ln ∧ R.rd ≤ R.rn ∧ 3 ≤ R.charge := by
  have cert : rows.all (fun r => decide (r.ld ≤ r.ln ∧ r.rd ≤ r.rn ∧ 3 ≤ r.charge)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp cert R h)

/-- A rational approximation generates candidate dyadic exponents. Each entry is checked by powers. -/
def floorGuess (d : Nat) : Nat := 5357552*d/1000000

def test (d : Nat) : Bool :=
  let k := floorGuess d
  let z := 41^d
  let b := k+1
  let t := 2^b
  decide (2^k ≤ z ∧ z < t) && rows.all (fun r =>
    decide (z*r.ln < t*r.ld → t*r.rn < 2*z*r.rd → 674 ≤ d ∧ 3639 ≤ b-1+r.charge))

def checkedBlock (q : Nat) : Bool :=
  (List.range 32).all (fun i => test (32*q+i))


end Repeated41DyadicCutoff
