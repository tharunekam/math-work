import Init
local notation "ℕ" => Nat

/-!
A Strong search endpoint uses minima from a candidate list to bound a product.
Deleting candidates increases those minima. The statements below work with
natural cross-products, including the truncated subtractions in the production
guard. The class capacity is an arbitrary natural number.

For SevenHighStrong, use the open anchors as `anchors`, the production anchor,
three and two tests as the three predicates, and `threeCapacity X` as `cap`.
The constant multipliers are `(2^256+1)*2188*succProd X` and
`2*2^256*2187*X.prod`. The production window check can be supplied as `side`.
-/

namespace W99.StrongFilter

def firstAt (v : ℕ) (test : ℕ → Bool) : List ℕ → ℕ
  | [] => v
  | p :: ps => if test p then min p (firstAt v test ps) else firstAt v test ps

theorem firstAt_lower {v : ℕ} (test : ℕ → Bool) (hv : 5 ≤ v) :
    ∀ xs : List ℕ, (∀ p ∈ xs, 5 ≤ p) → 5 ≤ firstAt v test xs := by
  intro xs
  induction xs with
  | nil =>
    intro _
    simpa [firstAt] using hv
  | cons p ps ih =>
    intro hall
    have hp : 5 ≤ p := hall p (by simp)
    have hps := ih (fun q hq => hall q (List.mem_cons_of_mem _ hq))
    cases ht : test p
    · simpa [firstAt, ht] using hps
    · simpa [firstAt, ht] using Nat.le_min_of_le_of_le hp hps

theorem firstAt_filter (v : ℕ) (test keep : ℕ → Bool) :
    ∀ xs : List ℕ, firstAt v test xs ≤ firstAt v test (xs.filter keep) := by
  intro xs
  induction xs with
  | nil => simp [firstAt]
  | cons p ps ih =>
    cases hk : keep p <;> cases ht : test p
    · simpa [firstAt, List.filter, hk, ht] using ih
    · simpa [firstAt, List.filter, hk, ht] using
        Nat.le_trans (Nat.min_le_right p (firstAt v test ps)) ih
    · simpa [firstAt, List.filter, hk, ht] using ih
    · simpa [firstAt, List.filter, hk, ht] using
        Nat.le_min_of_le_of_le (Nat.min_le_left p (firstAt v test ps))
          (Nat.le_trans (Nat.min_le_right p (firstAt v test ps)) ih)

theorem cross_gaps {x y : ℕ} (hx : 5 ≤ x) (hxy : x ≤ y) :
    (y + 1) * (x - 1) + 2 * (y - x) = (x + 1) * (y - 1) ∧
    (2 * (y + 1)) * (2*x - 1) + 6 * (y - x) = (2 * (x + 1)) * (2*y - 1) ∧
    (3 * (y + 1)) * (3*x - 5) + 24 * (y - x) = (3 * (x + 1)) * (3*y - 5) := by
  obtain ⟨a, ha⟩ : ∃ a : ℕ, x = a + 5 := ⟨x - 5, by omega⟩
  obtain ⟨b, hb⟩ : ∃ b : ℕ, y = x + b := ⟨y - x, by omega⟩
  have hgap : y - x = b := by omega
  have ax : x - 1 = a + 4 := by omega
  have ay : y - 1 = a + b + 4 := by omega
  have bx : 2*x - 1 = 2*a + 9 := by omega
  have byy : 2*y - 1 = 2*a + 2*b + 9 := by omega
  have cx : 3*x - 5 = 3*a + 10 := by omega
  have cy : 3*y - 5 = 3*a + 3*b + 10 := by omega
  simp only [hgap, ax, ay, bx, byy, cx, cy]
  simp only [hb, ha]
  constructor
  · grind
  constructor <;> grind

private theorem le_from_gap {a b g : ℕ} (h : a + g = b) : a ≤ b := by omega

private theorem cross_mul {a b c d e f g h : ℕ}
    (h₁ : a*d ≤ b*c) (h₂ : e*h ≤ f*g) : (a*e)*(d*h) ≤ (b*f)*(c*g) := by
  calc
    (a*e)*(d*h) = (a*d)*(e*h) := by ac_rfl
    _ ≤ (b*c)*(f*g) := Nat.mul_le_mul h₁ h₂
    _ = (b*f)*(c*g) := by ac_rfl

private theorem cross_pow {a b c d : ℕ} (h : a*d ≤ b*c) (k : ℕ) :
    a^k * d^k ≤ b^k * c^k := by
  induction k with
  | zero => simp
  | succ k ih => simpa only [Nat.pow_succ] using cross_mul ih h

def anchorNum (v : ℕ) (a : ℕ → ℕ → Bool) (anchors xs : List ℕ) : ℕ :=
  (anchors.map (fun q => firstAt v (a q) xs + 1)).prod

def anchorDen (v : ℕ) (a : ℕ → ℕ → Bool) (anchors xs : List ℕ) : ℕ :=
  (anchors.map (fun q => firstAt v (a q) xs - 1)).prod

private theorem anchor_cross (v : ℕ) (a : ℕ → ℕ → Bool) (keep : ℕ → Bool)
    (xs : List ℕ) (hv : 5 ≤ v) (hx : ∀ p ∈ xs, 5 ≤ p) (anchors : List ℕ) :
    anchorNum v a anchors (xs.filter keep) * anchorDen v a anchors xs ≤
      anchorNum v a anchors xs * anchorDen v a anchors (xs.filter keep) := by
  induction anchors with
  | nil => simp [anchorNum, anchorDen]
  | cons q qs ih =>
    have lo := firstAt_lower (a q) hv xs hx
    have up := firstAt_filter v (a q) keep xs
    have step := le_from_gap (cross_gaps lo up).1
    simpa only [anchorNum, anchorDen, List.map_cons, List.prod_cons] using cross_mul step ih

private theorem anchorDen_pos (v : ℕ) (a : ℕ → ℕ → Bool) (xs : List ℕ)
    (hv : 5 ≤ v) (hx : ∀ p ∈ xs, 5 ≤ p) (anchors : List ℕ) :
    0 < anchorDen v a anchors xs := by
  induction anchors with
  | nil => simp [anchorDen]
  | cons q qs ih =>
    have h := firstAt_lower (a q) hv xs hx
    have hp : 0 < firstAt v (a q) xs - 1 := by omega
    simpa only [anchorDen, List.map_cons, List.prod_cons] using Nat.mul_pos hp ih

def strongNum (v cap : ℕ) (anchors : List ℕ)
    (a : ℕ → ℕ → Bool) (three two : ℕ → Bool) (xs : List ℕ) : ℕ :=
  anchorNum v a anchors xs * (2 * (firstAt v three xs + 1))^cap *
    (3 * (firstAt v two xs + 1))

def strongDen (v cap : ℕ) (anchors : List ℕ)
    (a : ℕ → ℕ → Bool) (three two : ℕ → Bool) (xs : List ℕ) : ℕ :=
  anchorDen v a anchors xs * (2 * firstAt v three xs - 1)^cap *
    (3 * firstAt v two xs - 5)

theorem filter_cross (v cap : ℕ) (anchors : List ℕ) (a : ℕ → ℕ → Bool)
    (three two keep : ℕ → Bool) (xs : List ℕ) (hv : 5 ≤ v) (hx : ∀ p ∈ xs, 5 ≤ p) :
    strongNum v cap anchors a three two (xs.filter keep) * strongDen v cap anchors a three two xs ≤
    strongNum v cap anchors a three two xs * strongDen v cap anchors a three two (xs.filter keep) := by
  have h₀ := anchor_cross v a keep xs hv hx anchors
  have h₃ := le_from_gap
    (cross_gaps (firstAt_lower three hv xs hx) (firstAt_filter v three keep xs)).2.1
  have h₂ := le_from_gap
    (cross_gaps (firstAt_lower two hv xs hx) (firstAt_filter v two keep xs)).2.2
  exact cross_mul (cross_mul h₀ (cross_pow h₃ cap)) h₂

private theorem strongDen_pos (v cap : ℕ) (anchors : List ℕ) (a : ℕ → ℕ → Bool)
    (three two : ℕ → Bool) (xs : List ℕ) (hv : 5 ≤ v) (hx : ∀ p ∈ xs, 5 ≤ p) :
    0 < strongDen v cap anchors a three two xs := by
  have h₃ := firstAt_lower three hv xs hx
  have h₂ := firstAt_lower two hv xs hx
  have d₃ : 0 < 2 * firstAt v three xs - 1 := by omega
  have d₂ : 0 < 3 * firstAt v two xs - 5 := by omega
  exact Nat.mul_pos (Nat.mul_pos (anchorDen_pos v a xs hv hx anchors) (Nat.pow_pos d₃)) d₂

private theorem strict_transfer {A B n₀ d₀ n₁ d₁ : ℕ}
    (hc : n₁*d₀ ≤ n₀*d₁) (hd : 0 < d₁) (h : A*n₀ < B*d₀) : A*n₁ < B*d₁ := by
  have step₁ : (A*n₁)*d₀ ≤ (A*n₀)*d₁ := by
    simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left A hc
  have step₂ : (A*n₁)*d₀ < (B*d₁)*d₀ := by
    calc
      (A*n₁)*d₀ ≤ (A*n₀)*d₁ := step₁
      _ < (B*d₀)*d₁ := Nat.mul_lt_mul_of_pos_right h hd
      _ = (B*d₁)*d₀ := by ac_rfl
  exact Nat.lt_of_mul_lt_mul_right step₂

theorem strict_filter (A B v cap : ℕ) (anchors : List ℕ) (a : ℕ → ℕ → Bool)
    (three two keep : ℕ → Bool) (xs : List ℕ) (hv : 5 ≤ v) (hx : ∀ p ∈ xs, 5 ≤ p)
    (h : A * strongNum v cap anchors a three two xs < B * strongDen v cap anchors a three two xs) :
    A * strongNum v cap anchors a three two (xs.filter keep) <
      B * strongDen v cap anchors a three two (xs.filter keep) := by
  have hxf : ∀ p ∈ xs.filter keep, 5 ≤ p := fun p hp => hx p (List.mem_filter.mp hp).1
  exact strict_transfer (filter_cross v cap anchors a three two keep xs hv hx)
    (strongDen_pos v cap anchors a three two (xs.filter keep) hv hxf) h

theorem guard_filter (A B v cap : ℕ) (anchors : List ℕ) (a : ℕ → ℕ → Bool)
    (three two keep : ℕ → Bool) (xs : List ℕ) (side : Bool)
    (hv : 5 ≤ v) (hx : ∀ p ∈ xs, 5 ≤ p)
    (h : (side && Nat.blt (A * strongNum v cap anchors a three two xs)
      (B * strongDen v cap anchors a three two xs)) = true) :
    (side && Nat.blt (A * strongNum v cap anchors a three two (xs.filter keep))
      (B * strongDen v cap anchors a three two (xs.filter keep))) = true := by
  obtain ⟨hs, hg⟩ := Bool.and_eq_true_iff.mp h
  exact Bool.and_eq_true_iff.mpr ⟨hs, Nat.blt_eq.mpr
    (strict_filter A B v cap anchors a three two keep xs hv hx (Nat.blt_eq.mp hg))⟩

#print axioms cross_gaps
#print axioms firstAt_filter
#print axioms filter_cross
#print axioms strict_filter
#print axioms guard_filter
end W99.StrongFilter

universe u
namespace Nat
def bit (b : Bool) (n : Nat) : Nat :=
  cond b (2 * n + 1) (2 * n)

theorem shiftRight_one (n) : n >>> 1 = n / 2 := rfl

@[simp]
theorem bit_decide_mod_two_eq_one_shiftRight_one (n : Nat) : bit (n % 2 = 1) (n >>> 1) = n := by
  simp only [bit, shiftRight_one]
  cases mod_two_eq_zero_or_one n with | _ h => simpa [h] using Nat.div_add_mod n 2

theorem bit_testBit_zero_shiftRight_one (n : Nat) : bit (n.testBit 0) (n >>> 1) = n := by
  simp


theorem log2_eq_succ_log2_shiftRight {n : Nat} (hn : n >>> 1 ≠ 0) : n.log2 = (n >>> 1).log2.succ :=
  (log2_eq_iff (by rintro rfl; exact hn rfl)).mpr
    ⟨Nat.mul_le_of_le_div _ _ _ (log2_self_le hn), (div_lt_iff_lt_mul <| by decide).mp lt_log2_self⟩

/-- A recursion principle for `bit` representations of natural numbers.
  For a predicate `motive : Nat → Sort u`, if instances can be
  constructed for natural numbers of the form `bit b n`,
  they can be constructed for all natural numbers. -/
@[elab_as_elim, specialize, semireducible]
def binaryRec {motive : Nat → Sort u} (zero : motive 0) (bit : ∀ b n, motive n → motive (bit b n))
    (n : Nat) : motive n :=
  if n0 : n = 0 then congrArg motive n0 ▸ zero
  else
    let x := bit (1 &&& n != 0) (n >>> 1) (binaryRec zero bit (n >>> 1))
    congrArg motive n.bit_testBit_zero_shiftRight_one ▸ x
termination_by if n = 0 then 0 else n.log2.succ -- redundant, but removing causes slowdown
decreasing_by
  obtain _ | n := n; · exact (n0 rfl).elim
  obtain _ | n := n; · simp
  have : (n + 1 + 1) >>> 1 ≠ 0 := Nat.div_ne_zero_iff.mpr ⟨by decide, le_add_left ..⟩
  simpa only [if_neg n0, if_neg this, log2_eq_succ_log2_shiftRight this] using lt_succ_self _


end Nat

namespace SevenHigh
def subProdsLe (N : ℕ) : List ℕ → List ℕ
  | [] => [1]
  | c :: t => subProdsLe N t ++ ((subProdsLe N t).map (fun d => c * d)).filter (fun d => decide (d ≤ N))
def opens (X : List ℕ) : List ℕ :=
  X.filter (fun c => c != 547 && X.all (fun x => (x + 1) % c != 0))
def succProd (X : List ℕ) : ℕ := (X.map (fun x => x + 1)).prod
def powerRange (N U w : ℕ) : List ℕ :=
  let lo := (N / w).log2 + 1
  let top := (U / w).log2 + 1
  (List.range' lo (top - lo)).map (fun i => 2 ^ i * w - 1)
def seedResidues (p : ℕ) : Bool := p % 3 == 2 && p % 2097152 == 1
def allowedPowers (free : Bool) (N U w : ℕ) : List ℕ :=
  if free then powerRange N U w else
    let p := 2 * w - 1
    if decide (N ≤ p ∧ p < U) && seedResidues p then [p] else []
def rangeCandidates (hasSeed : Bool) (O : List ℕ) (S N U : ℕ) : List ℕ :=
  ((List.range 8).filter (fun j => (3 ^ j * S) % 3 ^ 8 != 0)).flatMap fun j =>
    let free := hasSeed || (3 ^ j * S) % 2187 != 0
    (subProdsLe (U / 3 ^ j) O).flatMap fun d => allowedPowers free N U (3 ^ j * d)
def ledgerLeftA (S : ℕ) : ℕ :=
  if (3 ^ 1 * S) % 3 ^ 8 == 0 then 0 else if (3 ^ 2 * S) % 3 ^ 8 == 0 then 1 else if (3 ^ 3 * S) % 3 ^ 8 == 0 then 2 else if (3 ^ 4 * S) % 3 ^ 8 == 0 then 3 else if (3 ^ 5 * S) % 3 ^ 8 == 0 then 4 else if (3 ^ 6 * S) % 3 ^ 8 == 0 then 5 else if (3 ^ 7 * S) % 3 ^ 8 == 0 then 6 else 7
def ledgerLeft (X : List ℕ) : ℕ := ledgerLeftA (succProd X)
end SevenHigh
namespace SevenHighStrong
open SevenHigh
def threeCapacity (X : List ℕ) : ℕ :=
  if X.any seedResidues then ledgerLeft X else ledgerLeft X - 1
end SevenHighStrong

namespace SevenHigh
def firstAt (bound : ℕ) (pred : ℕ → Bool) : List ℕ → ℕ
  | [] => bound
  | p :: ps => if pred p then min p (firstAt bound pred ps) else firstAt bound pred ps

end SevenHigh



namespace SevenArith
def hints (k : Nat) : Nat := (if k < 128 then (if k < 64 then (if k < 32 then (if k < 16 then (if k < 8 then (if k < 4 then (if k < 2 then (if k < 1 then 257 else 126928166903862985130902556499699827) else (if k < 3 then 352893324896725289193404383723609 else 2809684066345477146858929350614577)) else (if k < 6 then (if k < 5 then 17568916797064001 else 1616580387357433422324685866997635672603414821) else (if k < 7 then 90059724556599883120280027 else 507619355024348011049022689))) else (if k < 12 then (if k < 10 then (if k < 9 then 362783850562251006477836293 else 39809771177025946699) else (if k < 11 then 4574198928281174430271997 else 345646873042330424625552827021)) else (if k < 14 then (if k < 13 then 471802416750165527617637674853591 else 41152866781022154790785581315971080817474090001) else (if k < 15 then 54353493550090854539879 else 20365804684742884916974703027)))) else (if k < 24 then (if k < 20 then (if k < 18 then (if k < 17 then 1900093054194637910248224607807903480411 else 382865763854971643657623675965746329363253) else (if k < 19 then 3275087554490073682824457726849651009 else 17707205262992071)) else (if k < 22 then (if k < 21 then 12199495435117563807405917385547 else 12982203255580526323) else (if k < 23 then 13991703968157816463590540108191 else 140550034418618250896089))) else (if k < 28 then (if k < 26 then (if k < 25 then 466853576950732684466811873119509 else 1463104750860136516980269255890252599421365834497) else (if k < 27 then 135874595200873403030481432602463243335876429443 else 7711905741299704869639802084259664557)) else (if k < 30 then (if k < 29 then 225872379386256005653 else 3525914966476299101) else (if k < 31 then 3849125421522869296880008398313 else 52330117108865965903))))) else (if k < 48 then (if k < 40 then (if k < 36 then (if k < 34 then (if k < 33 then 3002992000111008445164346859359249 else 272800583151874749859) else (if k < 35 then 8309320334019861137588419730453423 else 591943748598707227515682328273033865553)) else (if k < 38 then (if k < 37 then 17571839419547579 else 67784888231533381696127799675817) else (if k < 39 then 816768461492276588451962364386286313213164851532283 else 10021368412956420721))) else (if k < 44 then (if k < 42 then (if k < 41 then 1612702218329821999949 else 58101506484647787998054064647) else (if k < 43 then 147266292291733 else 5816182248376444528652943757727881)) else (if k < 46 then (if k < 45 then 1358309052109276201330942905146932649 else 560021980042534769014633552274063) else (if k < 47 then 490943081901960404898560800454657401988299987 else 517802216290588751490113976847)))) else (if k < 56 then (if k < 52 then (if k < 50 then (if k < 49 then 1949313199459 else 8966645835964507712557920661) else (if k < 51 then 3646806716339906598559 else 722932919652288205461357931)) else (if k < 54 then (if k < 53 then 4807529473251460105804841917 else 422095260008988257677) else (if k < 55 then 535593843939106956627737 else 53137216070177393436233684283173839))) else (if k < 60 then (if k < 58 then (if k < 57 then 95634419074036021991660759 else 25958475677913575773629586329069644591077) else (if k < 59 then 229771185207154022228759075006208901 else 1649367454786816044666089490723361847)) else (if k < 62 then (if k < 61 then 132540633152746996353408793861351 else 127009102415645880394946067131) else (if k < 63 then 71335699578546269 else 95733786637363662538229)))))) else (if k < 96 then (if k < 80 then (if k < 72 then (if k < 68 then (if k < 66 then (if k < 65 then 153159812461910978486117 else 534119141332633) else (if k < 67 then 683626390091 else 73095545099070157940238838260961)) else (if k < 70 then (if k < 69 then 98521063551345138709 else 2792281639182264953) else (if k < 71 then 41006819229809063381 else 1254202866155329721))) else (if k < 76 then (if k < 74 then (if k < 73 then 7943655569406493548887119681 else 266129946659048774558657) else (if k < 75 then 147578600415834537876764518001529938363348821 else 538046577053550881)) else (if k < 78 then (if k < 77 then 4690474124295542063060153310523 else 172253933853017841445569683476686277) else (if k < 79 then 405789436632688226123716159628161 else 4249086131309813)))) else (if k < 88 then (if k < 84 then (if k < 82 then (if k < 81 then 34951702035897598319 else 621930356122871419786779343) else (if k < 83 then 1114100088016615367 else 497470021013279099789)) else (if k < 86 then (if k < 85 then 38936832024598174838391041 else 136203266642203374742360782357667) else (if k < 87 then 126054306625491511 else 513162401262151))) else (if k < 92 then (if k < 90 then (if k < 89 then 35117896641127936908539 else 28565527468214490720243520813961) else (if k < 91 then 4385737825158591431317 else 62335089578039967613)) else (if k < 94 then (if k < 93 then 594703559695343985145866550312933 else 1299493900286282893750524823) else (if k < 95 then 96768618415951836185023504264453 else 150826995203432109137459278387))))) else (if k < 112 then (if k < 104 then (if k < 100 then (if k < 98 then (if k < 97 then 17261416416235921 else 31861874271967401684955731191) else (if k < 99 then 8934503635702479986497 else 3271966116333682404062600390325497)) else (if k < 102 then (if k < 101 then 148686995268717646233047 else 90863258669831742689764203808722395295997) else (if k < 103 then 3384653262484541352573610588069 else 351832240065865530151849))) else (if k < 108 then (if k < 106 then (if k < 105 then 7454003 else 1487930233) else (if k < 107 then 15635224829420344258619535689363488355065781 else 24185391100331881860960422663)) else (if k < 110 then (if k < 109 then 1650031081523265551348312673073 else 25726774426785967762552275273835132109) else (if k < 111 then 749681325910729542554003560687 else 346335127065509)))) else (if k < 120 then (if k < 116 then (if k < 114 then (if k < 113 then 11851619084821426070777 else 151643336917875941543057711) else (if k < 115 then 79560659960153754825166513 else 34794955427871483592716599)) else (if k < 118 then (if k < 117 then 1746929348965716737 else 1652418065899220807466079420713214199690797) else (if k < 119 then 23564198488027 else 69700257082751552266702528049387))) else (if k < 124 then (if k < 122 then (if k < 121 then 88128041629594277 else 39923208389509941355525271693404997) else (if k < 123 then 1309653898657689229300909412572202021 else 6112221610722669746872717)) else (if k < 126 then (if k < 125 then 139220184811117 else 1967801767188772696363551774265935125801) else (if k < 127 then 59154807007939 else 508572652953316923556066118446408068778395050237))))))) else (if k < 192 then (if k < 160 then (if k < 144 then (if k < 136 then (if k < 132 then (if k < 130 then (if k < 129 then 3557302429896561472348301306343911 else 65227232740540929542912481416410586309865569353) else (if k < 131 then 82272880524308249 else 63258875543655788291)) else (if k < 134 then (if k < 133 then 674211960092244657446718848802051702053 else 1457346228695521605342359) else (if k < 135 then 2080144561123675681941849708983 else 2936895479736107))) else (if k < 140 then (if k < 138 then (if k < 137 then 254524536849957217 else 2912462873577557991329689) else (if k < 139 then 158192004281947 else 200711411056012908568192331)) else (if k < 142 then (if k < 141 then 1394510413669766166411635240083 else 552462530931619367323213) else (if k < 143 then 403465032024839186351866372934299803817390630328159120335183 else 13676359092040669871747)))) else (if k < 152 then (if k < 148 then (if k < 146 then (if k < 145 then 622915279357040822519 else 5086096512444889) else (if k < 147 then 4229717435360107159567436494571 else 1917108865206890261510437187)) else (if k < 150 then (if k < 149 then 7231930168075529639754233706911074225195935236363 else 34454763602405999) else (if k < 151 then 56894710958061260375632208536669 else 371406150295499039543094311106384513689))) else (if k < 156 then (if k < 154 then (if k < 153 then 1712587887280738478077 else 11791083319759687) else (if k < 155 then 4020238477479879270137 else 4281804531039052678560611830435920088751)) else (if k < 158 then (if k < 157 then 146396652641394621688937421119145452173939 else 57145144127096568770339819448177859) else (if k < 159 then 37861078108391899 else 376334191089114646923753571))))) else (if k < 176 then (if k < 168 then (if k < 164 then (if k < 162 then (if k < 161 then 911632834590885733477 else 31166472588691588361) else (if k < 163 then 6506649309549280096660424247581 else 117175267973733161324156069)) else (if k < 166 then (if k < 165 then 1990564533172854805911431 else 4476293657411772123818540512771) else (if k < 167 then 1390695337317722651 else 581794480722510800743368154901))) else (if k < 172 then (if k < 170 then (if k < 169 then 10228365824797013 else 51096746931897328243) else (if k < 171 then 1834682467957278972196817938303 else 84028678418467417)) else (if k < 174 then (if k < 173 then 12049053222791898133 else 4066480632287) else (if k < 175 then 3819564798264089697477162515543 else 14737461049)))) else (if k < 184 then (if k < 180 then (if k < 178 then (if k < 177 then 32097805381 else 1333922998224874871775080383955692787579) else (if k < 179 then 637534954046252613406219 else 15482661868294873823)) else (if k < 182 then (if k < 181 then 3419837047334846783266743475801 else 265939160666237647) else (if k < 183 then 1118429841019 else 13605283126448868501255417047))) else (if k < 188 then (if k < 186 then (if k < 185 then 4081398299323 else 56548214812777226915198241525202587447679) else (if k < 187 then 14790172818686436601 else 24915969623404469738237)) else (if k < 190 then (if k < 189 then 592602295764629401 else 635351527451) else (if k < 191 then 169222465120776242771 else 143083014660427720193204361922044757)))))) else (if k < 224 then (if k < 208 then (if k < 200 then (if k < 196 then (if k < 194 then (if k < 193 then 8710269822791439613202702406448121521 else 1197678189736440337455264839457533) else (if k < 195 then 867238447939260801440959512454278313 else 1737482790248417)) else (if k < 198 then (if k < 197 then 2710866180332927 else 81001099603) else (if k < 199 then 903302304029673534257557044761 else 889550311645623326632033))) else (if k < 204 then (if k < 202 then (if k < 201 then 2453144772549659 else 1995934811879726761) else (if k < 203 then 80047497896257213153819087 else 88444341945365776261218383977724767935288058271)) else (if k < 206 then (if k < 205 then 1790641957943828480129 else 569) else (if k < 207 then 3618729233272098490547141 else 112017389309075120969743)))) else (if k < 216 then (if k < 212 then (if k < 210 then (if k < 209 then 781947770121880499826521585604285607 else 245578135475909977284291371670046721341) else (if k < 211 then 464901517647770019482774982275756104130777 else 84226478981579494789)) else (if k < 214 then (if k < 213 then 951071352698639106293 else 49110154580530748293890539017859) else (if k < 215 then 1302722630514917994528677198581613942735088887 else 7999974042878922228086617745203))) else (if k < 220 then (if k < 218 then (if k < 217 then 181885103806733567 else 457387593003537140323) else (if k < 219 then 1412264914708331 else 7684406202818495550934980329235414455789437477)) else (if k < 222 then (if k < 221 then 11437842156178935656075569498523467 else 317131245701) else (if k < 223 then 289897793 else 1261949895802327))))) else (if k < 240 then (if k < 232 then (if k < 228 then (if k < 226 then (if k < 225 then 2723078178989238150995283483043735840840781 else 730199451423406624501493) else (if k < 227 then 490403 else 13939768911004755503448601)) else (if k < 230 then (if k < 229 then 156646014974510710267 else 227871122983030554586583237) else (if k < 231 then 31793687303298705091 else 208982633932573193621302624341845687))) else (if k < 236 then (if k < 234 then (if k < 233 then 7275792199615963441849 else 286463180323389517826563753699) else (if k < 235 then 8228832787757621758508330151959 else 833328034600800668202771636577867)) else (if k < 238 then (if k < 237 then 14297419299859639 else 6986565206867876355600039061876339284431256403) else (if k < 239 then 10051870847113 else 33066889504169)))) else (if k < 248 then (if k < 244 then (if k < 242 then (if k < 241 then 6019039406829286603 else 15540770892923959522877113) else (if k < 243 then 145876246273898627073453909151 else 183643879122073)) else (if k < 246 then (if k < 245 then 9295448484004971667131175307 else 741106655072274962153783) else (if k < 247 then 8432233998980965344521071 else 617678177436389519897326680168409))) else (if k < 252 then (if k < 250 then (if k < 249 then 2256909117125104274868684760922069666562731 else 167977652020725317328310321) else (if k < 251 then 17321052615947238779718607 else 84559152376067382539)) else (if k < 254 then (if k < 253 then 31120823514397 else 651673513859247662150930213803121) else (if k < 255 then 127206395251340224887844351 else (if k < 256 then 479115662600123608554428027 else 347)))))))))
def retry (p : Nat) : Nat := (if p < 18685 then (if p < 1495 then (if p < 469 then (if p < 235 then (if p < 129 then (if p < 77 then (if p < 51 then (if p < 33 then (if p < 21 then 3 else 3) else (if p < 35 then 3 else (if p < 39 then 5 else 3))) else (if p < 57 then (if p < 55 then 3 else 5) else (if p < 65 then 3 else (if p < 69 then 5 else 3)))) else (if p < 95 then (if p < 87 then (if p < 85 then 7 else 5) else (if p < 91 then 3 else (if p < 93 then 7 else 3))) else (if p < 111 then (if p < 105 then 5 else 3) else (if p < 115 then 3 else (if p < 119 then 5 else 7))))) else (if p < 187 then (if p < 155 then (if p < 141 then (if p < 133 then 3 else 7) else (if p < 143 then 3 else (if p < 145 then 11 else 5))) else (if p < 161 then (if p < 159 then 5 else 3) else (if p < 165 then 7 else (if p < 183 then 3 else 3)))) else (if p < 215 then (if p < 203 then (if p < 201 then 11 else 3) else (if p < 205 then 7 else (if p < 209 then 5 else 11))) else (if p < 219 then (if p < 217 then 5 else 7) else (if p < 221 then 3 else (if p < 231 then 13 else 3)))))) else (if p < 335 then (if p < 291 then (if p < 265 then (if p < 253 then (if p < 237 then 5 else 3) else (if p < 255 then 11 else (if p < 259 then 3 else 7))) else (if p < 273 then (if p < 267 then 5 else 3) else (if p < 285 then 3 else (if p < 287 then 3 else 7)))) else (if p < 319 then (if p < 301 then (if p < 295 then 3 else 5) else (if p < 303 then 7 else (if p < 305 then 3 else 5))) else (if p < 323 then (if p < 321 then 11 else 3) else (if p < 327 then 17 else (if p < 329 then 3 else 7))))) else (if p < 415 then (if p < 395 then (if p < 341 then (if p < 339 then 5 else 3) else (if p < 377 then 11 else (if p < 381 then 13 else 3))) else (if p < 407 then (if p < 403 then 5 else 13) else (if p < 411 then 11 else (if p < 413 then 3 else 7)))) else (if p < 445 then (if p < 429 then (if p < 417 then 5 else 3) else (if p < 435 then 3 else (if p < 437 then 3 else 19))) else (if p < 451 then (if p < 447 then 5 else 3) else (if p < 453 then 11 else (if p < 455 then 3 else 5))))))) else (if p < 791 then (if p < 627 then (if p < 535 then (if p < 511 then (if p < 473 then (if p < 471 then 7 else 3) else (if p < 493 then 11 else (if p < 505 then 17 else 5))) else (if p < 517 then (if p < 515 then 7 else 5) else (if p < 519 then 11 else (if p < 527 then 3 else 17)))) else (if p < 583 then (if p < 551 then (if p < 543 then 5 else 3) else (if p < 559 then 19 else (if p < 561 then 13 else 3))) else (if p < 597 then (if p < 591 then 11 else 3) else (if p < 615 then 3 else (if p < 623 then 3 else 7))))) else (if p < 703 then (if p < 665 then (if p < 645 then (if p < 629 then 3 else 17) else (if p < 655 then 3 else (if p < 663 then 5 else 3))) else (if p < 679 then (if p < 671 then 5 else 11) else (if p < 689 then 7 else (if p < 695 then 13 else 5)))) else (if p < 763 then (if p < 713 then (if p < 707 then 19 else 7) else (if p < 745 then 23 else (if p < 755 then 5 else 5))) else (if p < 779 then (if p < 767 then 7 else 13) else (if p < 781 then 19 else (if p < 785 then 11 else 5)))))) else (if p < 1023 then (if p < 915 then (if p < 871 then (if p < 815 then (if p < 803 then 7 else 11) else (if p < 835 then 5 else (if p < 851 then 5 else 23))) else (if p < 895 then (if p < 885 then 13 else 3) else (if p < 903 then 5 else (if p < 905 then 3 else 5)))) else (if p < 965 then (if p < 935 then (if p < 923 then 3 else 13) else (if p < 943 then 5 else (if p < 959 then 23 else 7))) else (if p < 989 then (if p < 987 then 5 else 3) else (if p < 1007 then 23 else (if p < 1015 then 19 else 5))))) else (if p < 1247 then (if p < 1141 then (if p < 1045 then (if p < 1027 then 3 else 13) else (if p < 1081 then 5 else (if p < 1095 then 23 else 3))) else (if p < 1221 then (if p < 1207 then 7 else 17) else (if p < 1235 then 3 else (if p < 1243 then 5 else 11)))) else (if p < 1333 then (if p < 1261 then (if p < 1253 then 29 else 7) else (if p < 1311 then 13 else (if p < 1313 then 3 else 13))) else (if p < 1379 then (if p < 1343 then 31 else 17) else (if p < 1407 then 7 else (if p < 1491 then 3 else 3)))))))) else (if p < 4935 then (if p < 2923 then (if p < 2065 then (if p < 1751 then (if p < 1605 then (if p < 1507 then (if p < 1501 then 5 else 19) else (if p < 1517 then 11 else (if p < 1547 then 37 else 7))) else (if p < 1633 then (if p < 1615 then 3 else 5) else (if p < 1645 then 23 else (if p < 1743 then 5 else 3)))) else (if p < 1807 then (if p < 1771 then (if p < 1767 then 17 else 3) else (if p < 1785 then 7 else (if p < 1793 then 3 else 11))) else (if p < 2047 then (if p < 1853 then 13 else 17) else (if p < 2055 then 23 else (if p < 2059 then 3 else 29))))) else (if p < 2235 then (if p < 2167 then (if p < 2091 then (if p < 2067 then 5 else 3) else (if p < 2101 then 3 else (if p < 2163 then 11 else 3))) else (if p < 2185 then (if p < 2173 then 11 else 41) else (if p < 2201 then 5 else (if p < 2233 then 31 else 7)))) else (if p < 2407 then (if p < 2255 then (if p < 2247 then 3 else 3) else (if p < 2265 then 5 else (if p < 2291 then 3 else 29))) else (if p < 2431 then (if p < 2415 then 29 else 3) else (if p < 2627 then 11 else (if p < 2751 then 37 else 3)))))) else (if p < 3567 then (if p < 3081 then (if p < 3013 then (if p < 2983 then (if p < 2941 then 37 else 17) else (if p < 3003 then 19 else (if p < 3007 then 3 else 31))) else (if p < 3045 then (if p < 3043 then 23 else 17) else (if p < 3055 then 3 else (if p < 3071 then 5 else 37)))) else (if p < 3477 then (if p < 3403 then (if p < 3255 then 3 else 3) else (if p < 3431 then 41 else (if p < 3439 then 47 else 19))) else (if p < 3531 then (if p < 3503 then 3 else 31) else (if p < 3535 then 3 else (if p < 3551 then 5 else 53))))) else (if p < 4191 then (if p < 4047 then (if p < 3795 then (if p < 3633 then 3 else 3) else (if p < 3913 then 3 else (if p < 3955 then 7 else 5))) else (if p < 4087 then (if p < 4081 then 3 else 7) else (if p < 4123 then 61 else (if p < 4183 then 7 else 47)))) else (if p < 4403 then (if p < 4321 then (if p < 4223 then 3 else 41) else (if p < 4323 then 29 else (if p < 4371 then 3 else 3))) else (if p < 4503 then (if p < 4495 then 7 else 5) else (if p < 4505 then 3 else (if p < 4531 then 5 else 23))))))) else (if p < 9727 then (if p < 6955 then (if p < 6095 then (if p < 5771 then (if p < 5005 then (if p < 4991 then 3 else 7) else (if p < 5133 then 5 else (if p < 5587 then 3 else 37))) else (if p < 5871 then (if p < 5863 then 29 else 11) else (if p < 5883 then 3 else (if p < 5983 then 3 else 31)))) else (if p < 6681 then (if p < 6601 then (if p < 6123 then 5 else 3) else (if p < 6603 then 7 else (if p < 6643 then 3 else 7))) else (if p < 6715 then (if p < 6685 then 3 else 5) else (if p < 6837 then 5 else (if p < 6851 then 3 else 13))))) else (if p < 8635 then (if p < 7141 then (if p < 7003 then (if p < 6987 then 5 else 3) else (if p < 7093 then 47 else (if p < 7095 then 41 else 3))) else (if p < 8083 then (if p < 7221 then 37 else 3) else (if p < 8255 then 59 else (if p < 8383 then 5 else 83)))) else (if p < 8827 then (if p < 8671 then (if p < 8643 then 5 else 3) else (if p < 8695 then 13 else (if p < 8823 then 5 else 3))) else (if p < 9541 then (if p < 9471 then 7 else 3) else (if p < 9545 then 7 else (if p < 9635 then 5 else 5)))))) else (if p < 13287 then (if p < 11523 then (if p < 10047 then (if p < 9951 then (if p < 9867 then 71 else 3) else (if p < 9983 then 3 else (if p < 10011 then 67 else 3))) else (if p < 10921 then (if p < 10137 then 3 else 3) else (if p < 11005 then 67 else (if p < 11387 then 5 else 59)))) else (if p < 12191 then (if p < 11935 then (if p < 11543 then 3 else 7) else (if p < 11937 then 5 else (if p < 12183 then 3 else 3))) else (if p < 12255 then (if p < 12243 then 73 else 3) else (if p < 12727 then 3 else (if p < 13015 then 11 else 5))))) else (if p < 16511 then (if p < 14287 then (if p < 13983 then (if p < 13363 then 3 else 7) else (if p < 14065 then 3 else (if p < 14091 then 5 else 3))) else (if p < 15181 then (if p < 14351 then 7 else 113) else (if p < 15655 then 17 else (if p < 16383 then 5 else 3)))) else (if p < 17391 then (if p < 16851 then (if p < 16815 then 11 else 3) else (if p < 17017 then 3 else (if p < 17143 then 7 else 7))) else (if p < 17871 then (if p < 17535 then 3 else (if p < 17655 then 3 else 3)) else (if p < 17967 then 3 else (if p < 18105 then 3 else 3))))))))) else (if p < 316407 then (if p < 77691 then (if p < 37587 then (if p < 26367 then (if p < 22015 then (if p < 19227 then (if p < 18795 then (if p < 18721 then 5 else 97) else (if p < 19057 then 3 else (if p < 19135 then 17 else 5))) else (if p < 20091 then (if p < 19303 then 3 else 97) else (if p < 20377 then 3 else (if p < 22011 then 7 else 3)))) else (if p < 23735 then (if p < 23217 then (if p < 22351 then 5 else 7) else (if p < 23305 then 3 else (if p < 23485 then 5 else 5))) else (if p < 24511 then (if p < 24495 then 5 else 3) else (if p < 25441 then 127 else (if p < 26265 then 13 else 3))))) else (if p < 32361 then (if p < 28427 then (if p < 27853 then (if p < 26727 then 3 else 3) else (if p < 28105 then 7 else (if p < 28417 then 5 else 157))) else (if p < 30481 then (if p < 28495 then 7 else 5) else (if p < 31537 then 11 else (if p < 31647 then 11 else 3)))) else (if p < 33015 then (if p < 32763 then (if p < 32383 then 3 else 13) else (if p < 32767 then 3 else (if p < 32893 then 7 else 7))) else (if p < 33681 then (if p < 33043 then 3 else 173) else (if p < 34615 then 3 else (if p < 35295 then 5 else 3)))))) else (if p < 52671 then (if p < 45543 then (if p < 39721 then (if p < 39345 then (if p < 37887 then 3 else 3) else (if p < 39463 then 3 else (if p < 39565 then 19 else 5))) else (if p < 40467 then (if p < 39831 then 11 else 3) else (if p < 40755 then 3 else (if p < 43053 then 3 else 3)))) else (if p < 48513 then (if p < 45731 then (if p < 45551 then 3 else 11) else (if p < 47541 then 7 else (if p < 48127 then 3 else 17))) else (if p < 52095 then (if p < 48895 then 3 else 5) else (if p < 52323 then 3 else (if p < 52545 then 3 else 3))))) else (if p < 66045 then (if p < 57057 then (if p < 53835 then (if p < 52735 then 3 else 5) else (if p < 55735 then 3 else (if p < 56823 then 5 else 3))) else (if p < 64477 then (if p < 61567 then 3 else 11) else (if p < 65527 then 7 else (if p < 65773 then 7 else 17)))) else (if p < 73087 then (if p < 70015 then (if p < 68901 then 3 else 3) else (if p < 70455 then 5 else (if p < 70863 then 3 else 3))) else (if p < 75601 then (if p < 73185 then 7 else 3) else (if p < 75945 then 19 else (if p < 77287 then 3 else 7))))))) else (if p < 153295 then (if p < 106743 then (if p < 81613 then (if p < 79871 then (if p < 78991 then (if p < 78207 then 3 else 3) else (if p < 79097 then 11 else (if p < 79663 then 19 else 29))) else (if p < 80367 then (if p < 80095 then 11 else 5) else (if p < 81103 then 3 else (if p < 81473 then 11 else 7)))) else (if p < 97455 then (if p < 82731 then (if p < 82705 then 7 else 5) else (if p < 95215 then 3 else (if p < 97027 then 5 else 7))) else (if p < 104095 then (if p < 101787 then 3 else 3) else (if p < 105247 then 5 else (if p < 105343 then 17 else 7))))) else (if p < 125095 then (if p < 112763 then (if p < 107601 then (if p < 107535 then 3 else 3) else (if p < 111435 then 3 else (if p < 112423 then 3 else 19))) else (if p < 114271 then (if p < 113367 then 7 else 3) else (if p < 121927 then 229 else (if p < 123123 then 13 else 3)))) else (if p < 140911 then (if p < 129007 then (if p < 126463 then 5 else 17) else (if p < 131047 then 23 else (if p < 134461 then 7 else 43))) else (if p < 148335 then (if p < 145015 then 29 else 5) else (if p < 150997 then 3 else (if p < 151845 then 7 else 3)))))) else (if p < 212583 then (if p < 178815 then (if p < 158205 then (if p < 156415 then (if p < 154623 then 5 else 3) else (if p < 157795 then 5 else (if p < 158191 then 5 else 11))) else (if p < 163081 then (if p < 160735 then 3 else 5) else (if p < 165385 then 17 else (if p < 175305 then 5 else 3)))) else (if p < 192223 then (if p < 182903 then (if p < 182207 then 3 else 29) else (if p < 185845 then 7 else (if p < 188413 then 5 else 29))) else (if p < 205545 then (if p < 200887 then 19 else 19) else (if p < 208803 then 3 else (if p < 211255 then 3 else 5))))) else (if p < 246207 then (if p < 226803 then (if p < 219583 then (if p < 212591 then 3 else 19) else (if p < 225055 then 7 else (if p < 225515 then 5 else 5))) else (if p < 227283 then (if p < 227103 then 3 else 3) else (if p < 241045 then 3 else (if p < 242905 then 5 else 5)))) else (if p < 279807 then (if p < 263245 then (if p < 262095 then 3 else 3) else (if p < 264187 then 5 else (if p < 265683 then 7 else 3))) else (if p < 306111 then (if p < 281827 then 3 else 7) else (if p < 310387 then 3 else (if p < 312823 then 7 else 7)))))))) else (if p < 3145703 then (if p < 964183 then (if p < 525271 then (if p < 391935 then (if p < 349503 then (if p < 326163 then (if p < 320271 then 3 else 3) else (if p < 327745 then 3 else (if p < 336603 then 5 else 3))) else (if p < 365781 then (if p < 365041 then 3 else 17) else (if p < 376831 then 3 else (if p < 380335 then 7 else 5)))) else (if p < 447051 then (if p < 434527 then (if p < 411091 then 3 else 31) else (if p < 441123 then 31 else (if p < 444405 then 3 else 3))) else (if p < 453607 then (if p < 451055 then 3 else 5) else (if p < 457963 then 7 else (if p < 487807 then 11 else 23))))) else (if p < 803455 then (if p < 610863 then (if p < 598015 then (if p < 584511 then 61 else 3) else (if p < 601447 then 5 else (if p < 610671 then 7 else 3))) else (if p < 638871 then (if p < 612105 then 3 else 3) else (if p < 652647 then 3 else (if p < 780283 then 3 else 7)))) else (if p < 851455 then (if p < 836605 then (if p < 832767 then 5 else 3) else (if p < 843771 then 5 else (if p < 850367 then 3 else 7))) else (if p < 856387 then (if p < 855807 then 5 else 3) else (if p < 883311 then 7 else (if p < 907207 then 3 else 7)))))) else (if p < 1729231 then (if p < 1221271 then (if p < 1097215 then (if p < 1052983 then (if p < 1009983 then 11 else 3) else (if p < 1056511 then 37 else (if p < 1056767 then 31 else 53))) else (if p < 1203405 then (if p < 1169407 then 5 else 47) else (if p < 1207983 then 3 else (if p < 1219695 then 3 else 3)))) else (if p < 1488831 then (if p < 1277951 then (if p < 1253235 then 71 else 3) else (if p < 1303583 then 83 else (if p < 1463421 then 89 else 3))) else (if p < 1653981 then (if p < 1491487 then 3 else 67) else (if p < 1700701 then 3 else (if p < 1720383 then 89 else 3))))) else (if p < 2483103 then (if p < 1948863 then (if p < 1780683 then (if p < 1730811 then 7 else 3) else (if p < 1831881 then 3 else (if p < 1928263 then 3 else 97))) else (if p < 2025343 then (if p < 1969951 then 3 else 59) else (if p < 2341887 then 19 else (if p < 2342527 then 3 else 11)))) else (if p < 2795523 then (if p < 2589951 then (if p < 2502591 then 3 else 3) else (if p < 2606797 then 3 else (if p < 2646687 then 17 else 3))) else (if p < 3076095 then (if p < 3012607 then 3 else 13) else (if p < 3079815 then 3 else (if p < 3135423 then 3 else 3))))))) else (if p < 27211135 then (if p < 8396223 then (if p < 4425661 then (if p < 3553935 then (if p < 3330607 then (if p < 3289065 then 11 else 3) else (if p < 3358761 then 7 else (if p < 3440767 then 3 else 11))) else (if p < 3819445 then (if p < 3566845 then 3 else 5) else (if p < 4222911 then 5 else (if p < 4226943 then 3 else 3)))) else (if p < 5982207 then (if p < 4683007 then (if p < 4589347 then 17 else 7) else (if p < 4847843 then 7 else (if p < 4886011 then 7 else 13))) else (if p < 6802815 then (if p < 6427135 then 3 else 5) else (if p < 7057981 then 3 else (if p < 7200127 then 7 else 11))))) else (if p < 14432533 then (if p < 12304381 then (if p < 9763923 then (if p < 8452095 then 3 else 3) else (if p < 10098177 then 3 else (if p < 11705331 then 3 else 3))) else (if p < 13435135 then (if p < 12582883 then 19 else 19) else (if p < 13933311 then 5 else (if p < 13942635 then 3 else 3)))) else (if p < 19202907 then (if p < 15398845 then (if p < 14548991 then 19 else 17) else (if p < 16033495 then 5 else (if p < 18036735 then 5 else 3))) else (if p < 20054863 then (if p < 19789455 then 3 else 3) else (if p < 20368815 then 29 else (if p < 26058747 then 3 else 3)))))) else (if p < 148514307 then (if p < 44736505 then (if p < 39099391 then (if p < 32294847 then (if p < 29028683 then 5 else 37) else (if p < 36627943 then 3 else (if p < 39030783 then 11 else 3))) else (if p < 39576495 then (if p < 39228991 then 67 else 37) else (if p < 40500733 then 3 else (if p < 44522985 then 7 else 3)))) else (if p < 74940415 then (if p < 53180983 then (if p < 48094615 then 5 else 5) else (if p < 58190847 then 29 else (if p < 66584067 then 3 else 3))) else (if p < 90166011 then (if p < 78186423 then 5 else 3) else (if p < 92263335 then 3 else (if p < 135135231 then 3 else 3))))) else (if p < 615815761 then (if p < 297007711 then (if p < 214310895 then (if p < 158301055 then 3 else 5) else (if p < 268435455 then 3 else (if p < 288585311 then 3 else 7))) else (if p < 357848407 then (if p < 356630043 then 7 else 3) else (if p < 402538503 then 7 else (if p < 411390973 then 3 else 7)))) else (if p < 1256124067 then (if p < 634447803 then (if p < 616132095 then 11 else 3) else (if p < 779997855 then 3 else (if p < 1224733263 then 3 else 3))) else (if p < 5135334915 then (if p < 1272897535 then 11 else (if p < 1337020567 then 5 else 23)) else (if p < 5368732671 then 3 else (if p < 7390100991 then 3 else 3))))))))))
def comp (v : Nat) : Bool :=
  let g := Nat.gcd v 3899961020841730776624599553164906938343998394951775472546516237434255768082350405
  let h := if g == 1 then Nat.gcd v (hints (v % 257)) else g
  let d := if h == v then retry v else h
  Nat.blt 1 d && Nat.blt d v && (v % d == 0)
end SevenArith


namespace SevenHigh
def memB (v : ℕ) : List ℕ → Bool
  | [] => false
  | x :: t => Nat.beq v x || memB v t
def upOkA (Pi S : ℕ) : Bool := Nat.ble (2 * 2187 * Pi) (2188 * S)
def noOpen (O : List ℕ) (p : ℕ) : Bool := O.all (fun c => (p+1) % c != 0)
def anchorCut (xs : List ℕ) (V c : ℕ) : ℕ := firstAt V (fun p => (p+1) % c == 0) xs
def threeCut (xs O : List ℕ) (V : ℕ) : ℕ := firstAt V (fun p => noOpen O p && (p+1)%3 == 0) xs
def twoCut (xs O : List ℕ) (V : ℕ) : ℕ := firstAt V (fun p => noOpen O p && (p+1)%3 != 0) xs
def precProd (W : List ℕ) : ℕ := (W.map (fun w => w-1)).prod
end SevenHigh




namespace SevenHigh
def compWith (F : Nat → Bool) (p : ℕ) : Bool := SevenArith.comp p || F p
def fastSkipWith (F : Nat → Bool) (known : List ℕ) (S Pi p : ℕ) : Bool :=
  upOkA (p*Pi) ((p+1)*S) || p == 3 || memB p known || compWith F p
def possibleRootsWith (F : Nat → Bool) (X : List ℕ) (L V : ℕ) : List ℕ :=
  (rangeCandidates (X.any seedResidues) (opens X) (succProd X) L V).filter fun p =>
    decide (L ≤ p) && !fastSkipWith F (X.filter (fun q => decide (L ≤ q))) (succProd X) X.prod p
end SevenHigh
namespace SevenHighStrong
open SevenHigh
def classNumerator (X xs O : List ℕ) (V : ℕ) : ℕ :=
  succProd (O.map (anchorCut xs V)) *
    (2 * (threeCut xs O V + 1)) ^ threeCapacity X
def classDenominator (X xs O : List ℕ) (V : ℕ) : ℕ :=
  precProd (O.map (anchorCut xs V)) *
    (2 * threeCut xs O V - 1) ^ threeCapacity X
def sharpOkWith (F : Nat → Bool) (X : List ℕ) (L V : ℕ) : Bool :=
  let xs := (possibleRootsWith) F X L V
  let O := (opens) X
  let A := classNumerator X xs O V
  let D := classDenominator X xs O V
  let t := twoCut xs O V
  decide (5 ≤ L ∧ L ≤ V) && Nat.blt ((2^256+1)*2188*succProd X*A*(3*(t+1)))
    (2*2^256*2187*X.prod*D*(3*t-5))
end SevenHighStrong



namespace SevenHigh
inductive SharpCert where
  | cut
  | node (bound window : ℕ) (children : List (ℕ × SharpCert))
end SevenHigh
namespace SevenHighStrong
open SevenHigh
def sharpCheckWith (F : Nat → Bool) (holes : List (List ℕ × ℕ)) :
    ℕ → List ℕ → ℕ → SharpCert → Bool
  | 0, _, _, _ => false
  | _ + 1, X, N, .cut => holes.any (fun h => h.1 == X && h.2 == N)
  | f + 1, X, N, .node U V branches =>
    let O := (opens) X
    let S := succProd X
    let Z := X.prod
    (sharpOkWith) F X U V && (N == U ||
      ((rangeCandidates (X.any seedResidues) O S N U).all (fun p => fastSkipWith F (X.filter (fun q => decide (N ≤ q))) S Z p || branches.any (fun b => b.1 == p)) &&
        branches.all (fun b => (sharpCheckWith) F holes f (b.1 :: X) (b.1 + 1) b.2)))
end SevenHighStrong



namespace W99.ResidualScreen
open SevenHigh
abbrev zeroScreen := fun _ : Nat => false
theorem skip_or (F : Nat → Bool) (known : List Nat) (S Z p : Nat) :
    SevenHigh.fastSkipWith F known S Z p = (SevenHigh.fastSkipWith zeroScreen known S Z p || F p) := by
  simp [SevenHigh.fastSkipWith, SevenHigh.compWith, zeroScreen, Bool.or_assoc]
theorem roots_filter (F : Nat → Bool) (Y : List Nat) (L W : Nat) :
    SevenHigh.possibleRootsWith F Y L W =
    (SevenHigh.possibleRootsWith zeroScreen Y L W).filter (fun p => !(F p)) := by
  unfold SevenHigh.possibleRootsWith
  rw [List.filter_filter]
  apply congrArg (fun f => (rangeCandidates (Y.any seedResidues) (opens Y) (succProd Y) L W).filter f)
  funext p
  rw [skip_or F]
  generalize decide (L ≤ p) = le
  generalize SevenHigh.fastSkipWith zeroScreen (Y.filter (fun q => decide (L ≤ q))) (succProd Y) Y.prod p = sk
  cases le <;> cases sk <;> cases F p <;> rfl

end W99.ResidualScreen
namespace Row6.FermatComposite



def fastModPow (a b m : Nat) : Nat :=
  Nat.binaryRec (1 % m) (fun bit _ r =>
    if bit then ((r * r) % m * (a % m)) % m else (r * r) % m) b
def fermatWitness (a p : Nat) : Bool :=
  decide (1 < a) && decide (a < p) && (fastModPow a (p - 1) p != 1)
def composite235 (p : Nat) : Bool :=
  fermatWitness 2 p || fermatWitness 3 p || fermatWitness 5 p

end Row6.FermatComposite
namespace SevenHigh
def comp (p : ℕ) : Bool := SevenArith.comp p || Row6.FermatComposite.composite235 p
def fastSkip (known : List ℕ) (S Pi p : ℕ) : Bool :=
  upOkA (p*Pi) ((p+1)*S) || p == 3 || memB p known || comp p
def possibleRoots (X : List ℕ) (L V : ℕ) : List ℕ :=
  (rangeCandidates (X.any seedResidues) (opens X) (succProd X) L V).filter fun p =>
    decide (L ≤ p) && !fastSkip (X.filter (fun q => decide (L ≤ q))) (succProd X) X.prod p
end SevenHigh
namespace SevenHighStrong
open SevenHigh
def sharpOk (X : List ℕ) (L V : ℕ) : Bool :=
  let xs := (possibleRoots) X L V
  let O := (opens) X
  let A := classNumerator X xs O V
  let D := classDenominator X xs O V
  let t := twoCut xs O V
  decide (5 ≤ L ∧ L ≤ V) && Nat.blt ((2^256+1)*2188*succProd X*A*(3*(t+1)))
    (2*2^256*2187*X.prod*D*(3*t-5))
end SevenHighStrong


namespace SevenHighStrong
open SevenHigh
def sharpCheck (holes : List (List ℕ × ℕ)) :
    ℕ → List ℕ → ℕ → SharpCert → Bool
  | 0, _, _, _ => false
  | _ + 1, X, N, .cut => holes.any (fun h => h.1 == X && h.2 == N)
  | f + 1, X, N, .node U V branches =>
    let O := (opens) X
    let S := succProd X
    let Z := X.prod
    (sharpOk) X U V && (N == U ||
      ((rangeCandidates (X.any seedResidues) O S N U).all (fun p => fastSkip (X.filter (fun q => decide (N ≤ q))) S Z p || branches.any (fun b => b.1 == p)) &&
        branches.all (fun b => (sharpCheck) holes f (b.1 :: X) (b.1 + 1) b.2)))
end SevenHighStrong


namespace W99.StrongFilter.W43
open SevenHigh

private def anchorLabel (c p : Nat) := (p+1) % c == 0
private def threeLabel (o : List Nat) (p : Nat) := noOpen o p && (p+1)%3 == 0
private def twoLabel (o : List Nat) (p : Nat) := noOpen o p && (p+1)%3 != 0

private theorem firstAt_w43 (v : Nat) (test : Nat → Bool) (xs : List Nat) :
    W99.StrongFilter.firstAt v test xs = SevenHigh.firstAt v test xs := by
  induction xs with
  | nil => rfl
  | cons p ps ih =>
    cases ht : test p <;> simp [W99.StrongFilter.firstAt, SevenHigh.firstAt, ht, ih]

private theorem num_w43 (x xs o : List Nat) (v : Nat) :
    strongNum v (SevenHighStrong.threeCapacity x) o anchorLabel (threeLabel o) (twoLabel o) xs =
    SevenHighStrong.classNumerator x xs o v * (3 * (twoCut xs o v + 1)) := by
  simp only [strongNum, anchorNum, SevenHighStrong.classNumerator, succProd, List.map_map,
    Function.comp_def, firstAt_w43, anchorCut, threeCut, twoCut]
  rfl

private theorem den_w43 (x xs o : List Nat) (v : Nat) :
    strongDen v (SevenHighStrong.threeCapacity x) o anchorLabel (threeLabel o) (twoLabel o) xs =
    SevenHighStrong.classDenominator x xs o v * (3 * twoCut xs o v - 5) := by
  simp only [strongDen, anchorDen, SevenHighStrong.classDenominator, precProd, List.map_map,
    Function.comp_def, firstAt_w43, anchorCut, threeCut, twoCut]
  rfl

private abbrev leftFactor (x : List Nat) := (2^256+1)*2188*succProd x
private abbrev rightFactor (x : List Nat) := 2*2^256*2187*x.prod

def checkList (x : List Nat) (l v : Nat) (xs : List Nat) : Bool :=
  let o := opens x
  let t := twoCut xs o v
  decide (5 ≤ l ∧ l ≤ v) &&
    Nat.blt (leftFactor x * SevenHighStrong.classNumerator x xs o v * (3*(t+1)))
      (rightFactor x * SevenHighStrong.classDenominator x xs o v * (3*t-5))

private theorem checkList_eq (x : List Nat) (l v : Nat) (xs : List Nat) :
    checkList x l v xs = (decide (5 ≤ l ∧ l ≤ v) &&
      Nat.blt (leftFactor x * strongNum v (SevenHighStrong.threeCapacity x) (opens x)
        anchorLabel (threeLabel (opens x)) (twoLabel (opens x)) xs)
        (rightFactor x * strongDen v (SevenHighStrong.threeCapacity x) (opens x)
        anchorLabel (threeLabel (opens x)) (twoLabel (opens x)) xs)) := by
  simp only [checkList, num_w43, den_w43, Nat.mul_assoc]

theorem checkList_filter (x xs : List Nat) (l v : Nat) (keep : Nat → Bool)
    (hx : ∀ p ∈ xs, l ≤ p) (h : checkList x l v xs = true) :
    checkList x l v (xs.filter keep) = true := by
  have side : decide (5 ≤ l ∧ l ≤ v) = true := (Bool.and_eq_true_iff.mp h).1
  have bounds : 5 ≤ l ∧ l ≤ v := of_decide_eq_true side
  rw [checkList_eq] at h ⊢
  exact guard_filter (leftFactor x) (rightFactor x) v (SevenHighStrong.threeCapacity x)
    (opens x) anchorLabel (threeLabel (opens x)) (twoLabel (opens x)) keep xs
    (decide (5 ≤ l ∧ l ≤ v)) (Nat.le_trans bounds.1 bounds.2)
    (fun p hp => Nat.le_trans bounds.1 (hx p hp)) h

open W99.ResidualScreen

theorem withScreen_of_zero (f : Nat → Bool) (x : List Nat) (l v : Nat)
    (h : SevenHighStrong.sharpOkWith zeroScreen x l v = true) :
    SevenHighStrong.sharpOkWith f x l v = true := by
  change checkList x l v (possibleRootsWith zeroScreen x l v) = true at h
  change checkList x l v (possibleRootsWith f x l v) = true
  rw [roots_filter f x l v]
  apply checkList_filter x _ l v _ _ h
  intro p hp
  have hp' := (List.mem_filter.mp hp).2
  exact of_decide_eq_true (Bool.and_eq_true_iff.mp hp').1

theorem production_of_zero (x : List Nat) (l v : Nat)
    (h : SevenHighStrong.sharpOkWith zeroScreen x l v = true) :
    SevenHighStrong.sharpOk x l v = true :=
  withScreen_of_zero Row6.FermatComposite.composite235 x l v h

/-- Transfer an entire empty-child node, including its lower branching window. -/
theorem empty_node_of_zero (f : Nat → Bool) (x : List Nat) (n u v : Nat)
    (h : SevenHighStrong.sharpCheckWith zeroScreen [] 1 x n (.node u v []) = true) :
    SevenHighStrong.sharpCheckWith f [] 1 x n (.node u v []) = true := by
  simp only [SevenHighStrong.sharpCheckWith, List.any_nil, List.all_nil,
    Bool.or_false, Bool.and_true] at h ⊢
  obtain ⟨hg, hb⟩ := Bool.and_eq_true_iff.mp h
  refine Bool.and_eq_true_iff.mpr ⟨withScreen_of_zero f x u v hg, ?_⟩
  rcases Bool.or_eq_true_iff.mp hb with hn | hclear
  · exact Bool.or_eq_true_iff.mpr (Or.inl hn)
  · apply Bool.or_eq_true_iff.mpr
    right
    apply List.all_eq_true.mpr
    intro p hp
    have hz := List.all_eq_true.mp hclear p hp
    rw [skip_or f, hz]
    rfl

theorem production_empty_of_zero (x : List Nat) (n u v : Nat)
    (h : SevenHighStrong.sharpCheckWith zeroScreen [] 1 x n (.node u v []) = true) :
    SevenHighStrong.sharpCheck [] 1 x n (.node u v []) = true :=
  empty_node_of_zero Row6.FermatComposite.composite235 x n u v h

#print axioms checkList_filter
#print axioms production_of_zero
#print axioms production_empty_of_zero
end W99.StrongFilter.W43

namespace W99.OneBound147775
open W99.ResidualScreen
abbrev X : List Nat := [1117, 991, 751, 191, 47, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547]
abbrev U : Nat := 1118
abbrev V : Nat := 17888
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem full_pool_bound : SevenHighStrong.sharpOkWith zeroScreen X U V = true := by decide +kernel
theorem production_scalar : SevenHighStrong.sharpOk X U V = true :=
  W99.StrongFilter.W43.production_of_zero X U V full_pool_bound
theorem production_terminal : SevenHighStrong.sharpCheck [] 1 X U (.node U V []) = true := by
  simp [SevenHighStrong.sharpCheck,production_scalar]
#print axioms full_pool_bound
#print axioms production_terminal
end W99.OneBound147775

namespace W99.OneBound883939
open W99.ResidualScreen
abbrev X : List Nat := [6343, 5503, 4831, 3061, 1531, 751, 383, 151, 127, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547]
abbrev U : Nat := 6344
abbrev V : Nat := 101504
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem full_pool_bound : SevenHighStrong.sharpOkWith zeroScreen X U V = true := by decide +kernel
theorem production_scalar : SevenHighStrong.sharpOk X U V = true :=
  W99.StrongFilter.W43.production_of_zero X U V full_pool_bound
theorem production_terminal : SevenHighStrong.sharpCheck [] 1 X U (.node U V []) = true := by
  simp [SevenHighStrong.sharpCheck,production_scalar]
#print axioms full_pool_bound
#print axioms production_terminal
end W99.OneBound883939
namespace W99.StrongFilter.W43
open SevenHigh W99.ResidualScreen

/-- Deleting additional composite candidates preserves every accepted certificate. -/
theorem tree_of_zero (f : Nat → Bool) (holes : List (List Nat × Nat)) :
    ∀ (fuel : Nat) (x : List Nat) (n : Nat) (tree : SharpCert),
      SevenHighStrong.sharpCheckWith zeroScreen holes fuel x n tree = true →
      SevenHighStrong.sharpCheckWith f holes fuel x n tree = true := by
  intro fuel
  induction fuel with
  | zero => intro x n tree h; exact h
  | succ fuel ih =>
    intro x n tree h
    cases tree with
    | cut => exact h
    | node u v bs =>
      simp only [SevenHighStrong.sharpCheckWith] at h ⊢
      obtain ⟨hg, hb⟩ := Bool.and_eq_true_iff.mp h
      refine Bool.and_eq_true_iff.mpr ⟨withScreen_of_zero f x u v hg, ?_⟩
      rcases Bool.or_eq_true_iff.mp hb with hsame | hstep
      · exact Bool.or_eq_true_iff.mpr (Or.inl hsame)
      · obtain ⟨hc, hchildren⟩ := Bool.and_eq_true_iff.mp hstep
        apply Bool.or_eq_true_iff.mpr
        right
        refine Bool.and_eq_true_iff.mpr ⟨?_, ?_⟩
        · apply List.all_eq_true.mpr
          intro p hp
          rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp hc p hp) with rejected | child
          · apply Bool.or_eq_true_iff.mpr
            left
            rw [skip_or f, rejected]
            rfl
          · exact Bool.or_eq_true_iff.mpr (Or.inr child)
        · apply List.all_eq_true.mpr
          intro b hb
          exact ih (b.1 :: x) (b.1+1) b.2 (List.all_eq_true.mp hchildren b hb)

theorem actual_tree (holes : List (List Nat × Nat)) :
    ∀ (fuel : Nat) (x : List Nat) (n : Nat) (tree : SharpCert),
      SevenHighStrong.sharpCheckWith Row6.FermatComposite.composite235 holes fuel x n tree =
      SevenHighStrong.sharpCheck holes fuel x n tree := by
  intro fuel
  induction fuel with
  | zero => intro x n tree; rfl
  | succ fuel ih =>
    intro x n tree
    cases tree with
    | cut => rfl
    | node u v bs =>
      simp only [SevenHighStrong.sharpCheckWith, SevenHighStrong.sharpCheck, ih] <;> rfl

theorem production_tree_of_zero (holes : List (List Nat × Nat)) (fuel : Nat)
    (x : List Nat) (n : Nat) (tree : SharpCert)
    (h : SevenHighStrong.sharpCheckWith zeroScreen holes fuel x n tree = true) :
    SevenHighStrong.sharpCheck holes fuel x n tree = true := by
  rw [← actual_tree]
  exact tree_of_zero Row6.FermatComposite.composite235 holes fuel x n tree h

#print axioms production_tree_of_zero
end W99.StrongFilter.W43

namespace W99.Subtree374858
abbrev X : List Nat := [962431,524287,507901,253951,12241,8191,6121,4111,3061,1531,383,257,103,73,43,37,31,19,13,11,7,5,23,137,547]
abbrev N : Nat := 962432
abbrev tree : SevenHigh.SharpCert := (SevenHigh.SharpCert.node 1566848 25069568 [(1048447,(SevenHigh.SharpCert.node 2096894 33550304 [(1566847,(SevenHigh.SharpCert.node 16777184 268434944 [(16777183,(SevenHigh.SharpCert.node 536870880 8589934080 []))])),(1924861,(SevenHigh.SharpCert.node 16777183 268434928 [])),(2096893,(SevenHigh.SharpCert.node 16777183 268434928 []))])),(1048573,(SevenHigh.SharpCert.node 1924862 30797792 [(1566847,(SevenHigh.SharpCert.node 200796288 3212740608 [])),(1924861,(SevenHigh.SharpCert.node 61595551 985528816 []))])),(1566847,(SevenHigh.SharpCert.node 1924862 30797792 [(1924861,(SevenHigh.SharpCert.node 1924862 30797792 []))]))])
abbrev depth : Nat := 4
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem zero_pool : SevenHighStrong.sharpCheckWith W99.ResidualScreen.zeroScreen [] depth X N tree = true := by decide +kernel
theorem production : SevenHighStrong.sharpCheck [] depth X N tree = true :=
  W99.StrongFilter.W43.production_tree_of_zero [] depth X N tree zero_pool
#print axioms zero_pool
#print axioms production
end W99.Subtree374858

namespace W99.Subtree797648
abbrev X : List Nat := [23895847,2473453,1236727,524287,154591,6007,5503,4831,1951,1663,1531,751,383,151,127,61,47,43,31,19,13,11,7,5,23,137,547]
abbrev N : Nat := 23895848
abbrev tree : SevenHigh.SharpCert := (SevenHigh.SharpCert.node 97649792 1562396672 [(24412447,(SevenHigh.SharpCert.node 1567916320 25086661120 [])),(47791693,(SevenHigh.SharpCert.node 97649792 1562396672 [(49209343,(SevenHigh.SharpCert.node 1431308287 22900932592 [])),(54493183,(SevenHigh.SharpCert.node 97649792 1562396672 [(97649791,(SevenHigh.SharpCert.node 2147483647 34359738352 []))])),(66113041,(SevenHigh.SharpCert.node 66113042 1057808672 [])),(97649791,(SevenHigh.SharpCert.node 97649792 1562396672 []))])),(49209343,(SevenHigh.SharpCert.node 54493184 871890944 [(54493183,(SevenHigh.SharpCert.node 1431308287 22900932592 []))])),(54493183,(SevenHigh.SharpCert.node 97649792 1562396672 [(66113041,(SevenHigh.SharpCert.node 66113042 1057808672 [])),(97649791,(SevenHigh.SharpCert.node 97649792 1562396672 []))])),(66113041,(SevenHigh.SharpCert.node 66113042 1057808672 [])),(97649791,(SevenHigh.SharpCert.node 97649792 1562396672 []))])
abbrev depth : Nat := 4
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem zero_pool : SevenHighStrong.sharpCheckWith W99.ResidualScreen.zeroScreen [] depth X N tree = true := by decide +kernel
theorem production : SevenHighStrong.sharpCheck [] depth X N tree = true :=
  W99.StrongFilter.W43.production_tree_of_zero [] depth X N tree zero_pool
#print axioms zero_pool
#print axioms production
end W99.Subtree797648
