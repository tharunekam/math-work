import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R2_H1_R1_H1_R1
import Mathlib.Tactic.NormNum.Prime

/-!
# Canonical regional candidate for Erdős 1052 at w = 10321

Session sess-20261214-0606-b3e8. Every imported proof body and its original
credits are retained below. This internal candidate targets only w = 10321;
the complete original H3 assertion remains a separate obligation.
-/

/- Module body: H3PrunedPackingB3e8 -/
section

/-!
# Conditional bridge for the registered Erdős 1052 H3 target

The ordinary and six-hole verification obligations remain explicit assumptions.
This copy preserves the original mathematics and removes documented style warnings.
Original proof and repairs: witeg4, d425, 58f9, 53e6, ccd4, e6b4 and contributors;
archive authentication: da78. Warning repair: sess-20261211-2239-0366.
-/

section
namespace WitegFiniteAbundance
def slabExponent (L v : Nat) : Nat := (L / v).log2 + 1
def tagProducts (L : Nat) : List Nat → List Nat
  | [] => [1]
  | q :: qs =>
    let rest := tagProducts L qs
    rest ++ (rest.map (q * ·)).filter (· < L)
def slabCandidates (L w : Nat) (tags : List Nat) (permit : Nat → Bool) : List (Nat × Nat) :=
  (tagProducts L tags).flatMap fun d =>
    (List.range (L.log2 + 1)).filterMap fun i =>
      let v := w ^ i * d
      let p := 2 ^ slabExponent L v * v - 1
      if v < L ∧ L ≤ p ∧ p < 2*L ∧ permit p then some (p,d) else none
def selections {α : Type} : List α → List (List α)
  | [] => [[]]
  | x :: xs =>
    let tail := selections xs
    tail ++ tail.map (x :: ·)
def admissibleChoices (pool : Nat) (candidates : List (Nat × Nat)) : List (List (Nat × Nat)) :=
  (selections candidates).filter (fun xs => decide ((xs.map Prod.snd).prod ∣ pool))
end WitegFiniteAbundance
namespace WitegDonorFilter
def powStep (a m : Nat) : Nat → Nat → Nat
  | 0, _ => 1 % m
  | fuel + 1, e => (powStep a m fuel (e/2) ^ 2 * a ^ (e%2)) % m
def powMod (a e m : Nat) : Nat := powStep a m (e.log2+1) e
def permitted (w p : Nat) : Bool :=
  decide (2100 ≤ p ∧ p ≠ w) &&
  [3,5,7,19].all (fun q => (p+1)%q != 0) &&
  [2,3,5,7,11].all (fun a => powMod a (p-1) p == 1)
end WitegDonorFilter
namespace WitegSlabJump
def jump (L x y : Nat) : Nat := max L (2 ^ (x / (y - x) + 1).log2)
end WitegSlabJump
end

section
namespace WitegTreeTraversal
inductive Decision (S : Type) where
  | lower
  | upper
  | cutoff
  | children (next : List (Option S))
structure Count where
  visited : Nat := 0
  lower : Nat := 0
  upper : Nat := 0
  unresolved : Nat := 0
  deriving BEq, DecidableEq, Repr
instance : Add Count where
  add a b := ⟨a.visited + b.visited, a.lower + b.lower,
    a.upper + b.upper, a.unresolved + b.unresolved⟩
def childrenCount {S : Type} (f : S → Count) : List (Option S) → Count
  | [] => {}
  | none :: rest => { unresolved := 1 : Count } + childrenCount f rest
  | some s :: rest => f s + childrenCount f rest
def visit {S : Type} (dispatch : S → Decision S) : Nat → S → Count
  | 0, _ => { visited := 1, unresolved := 1 }
  | depth+1, s =>
    match dispatch s with
    | .lower => { visited := 1, lower := 1 }
    | .upper => { visited := 1, upper := 1 }
    | .cutoff => { visited := 1, unresolved := 1 }
    | .children cs => { visited := 1 : Count } + childrenCount (visit dispatch depth) cs
private theorem child_closed {S : Type} (f : S → Count) {cs : List (Option S)}
    (ok : (childrenCount f cs).unresolved = 0) :
    none ∉ cs ∧ ∀ s, some s ∈ cs → (f s).unresolved = 0 := by
  induction cs with
  | nil => simp
  | cons child rest ih =>
    cases child with
    | none =>
      change 1 + (childrenCount f rest).unresolved = 0 at ok
      omega
    | some c =>
      change (f c).unresolved + (childrenCount f rest).unresolved = 0 at ok
      have htail := ih (by omega)
      refine ⟨by simpa using htail.1, ?_⟩
      intro s hs
      rcases List.mem_cons.mp hs with e | m
      · cases e
        omega
      · exact htail.2 s m
theorem excludes {S : Type} (dispatch : S → Decision S) (genuine : S → Prop)
    (preserves : ∀ s, genuine s → match dispatch s with
      | .lower | .upper => False
      | .cutoff => True
      | .children cs => none ∈ cs ∨ ∃ child, some child ∈ cs ∧ genuine child)
    (depth : Nat) (s : S) (closed : (visit dispatch depth s).unresolved = 0) :
    ¬ genuine s := by
  intro real
  induction depth generalizing s with
  | zero => simp [visit] at closed
  | succ d ih =>
    have witness := preserves s real
    cases h : dispatch s with
    | lower => simp only [h] at witness
    | upper => simp only [h] at witness
    | cutoff => simp [visit, h] at closed
    | children cs =>
      rw [visit, h] at closed
      change 0 + (childrenCount (visit dispatch d) cs).unresolved = 0 at closed
      have checked := child_closed (visit dispatch d) (Nat.zero_add _ ▸ closed)
      rw [h] at witness
      rcases witness with fail | ⟨child, mem, genuineChild⟩
      · exact checked.1 fail
      · exact ih child (checked.2 child mem) genuineChild
end WitegTreeTraversal
end

section
namespace WitegTagConsume
def step (state : Nat × List Nat) (q : Nat) : Nat × List Nat :=
  if state.1 % q == 0 then (state.1 / q, q :: state.2) else state
def consume (tags : List Nat) (left : Nat) : Nat × List Nat :=
  tags.foldl step (left, [])
private theorem decompose {tags : List Nat}
    (positive : ∀ q ∈ tags, 0 < q)
    (prime : ∀ q ∈ tags, ∀ d, d ∣ q → d = 1 ∨ d = q)
    {left : Nat} (divides : left ∣ tags.prod) (acc : List Nat) :
    ∃ kept : List Nat, kept.Sublist tags ∧ kept.prod = left ∧
      tags.foldl step (left, acc) = (1, kept.reverse ++ acc) := by
  induction tags generalizing left acc with
  | nil =>
    have one : left = 1 := Nat.eq_one_of_dvd_one divides
    subst left
    exact ⟨[], .slnil, rfl, rfl⟩
  | cons q qs ih =>
    have qp : 0 < q := positive q (by simp)
    have pos' : ∀ r ∈ qs, 0 < r := fun r hr => positive r (List.mem_cons_of_mem q hr)
    have pr' : ∀ r ∈ qs, ∀ d, d ∣ r → d = 1 ∨ d = r :=
      fun r hr => prime r (List.mem_cons_of_mem q hr)
    by_cases paid : q ∣ left
    · have mul : q * (left / q) = left := Nat.mul_div_cancel' paid
      have rest : left/q ∣ qs.prod := by
        apply (Nat.mul_dvd_mul_iff_left qp).mp
        rw [mul]
        exact divides
      obtain ⟨kept, sub, prod, result⟩ := ih pos' pr' rest (q :: acc)
      refine ⟨q :: kept, .cons_cons _ sub, by rw [List.prod_cons, prod, mul], ?_⟩
      simpa [List.foldl_cons, step, Nat.mod_eq_zero_of_dvd paid, List.append_assoc] using result
    · have cop : Nat.Coprime left q := by
        rcases prime q (by simp) _ (Nat.gcd_dvd_right left q) with h | h
        · exact h
        · exact False.elim (paid (h ▸ Nat.gcd_dvd_left left q))
      have rest : left ∣ qs.prod := cop.dvd_of_dvd_mul_left divides
      obtain ⟨kept, sub, prod, result⟩ := ih pos' pr' rest acc
      refine ⟨kept, .cons _ sub, prod, ?_⟩
      have nonzero : left % q ≠ 0 := fun h => paid (Nat.dvd_of_mod_eq_zero h)
      simpa [List.foldl_cons, step, nonzero] using result
theorem consume_exact {tags : List Nat}
    (positive : ∀ q ∈ tags, 0 < q)
    (prime : ∀ q ∈ tags, ∀ d, d ∣ q → d = 1 ∨ d = q)
    {left : Nat} (divides : left ∣ tags.prod) :
    (consume tags left).1 = 1 ∧ (consume tags left).2.prod = left ∧
      (consume tags left).2.reverse.Sublist tags := by
  obtain ⟨kept, sub, prod, result⟩ := decompose positive prime divides []
  simp only [consume, result, List.append_nil, List.reverse_reverse, List.prod_reverse]
  exact ⟨True.intro, prod, sub⟩
end WitegTagConsume
end

section
namespace WitegForest
abbrev Pair := Nat × Nat
structure Fraction where
  num : Nat
  den : Nat
namespace Fraction
def norm (n d : Nat) : Fraction :=
  let g := n.gcd d
  ⟨n/g,d/g⟩
def mul (a b : Fraction) : Fraction := norm (a.num*b.num) (a.den*b.den)
def add (a b : Fraction) : Fraction := norm (a.num*b.den+b.num*a.den) (a.den*b.den)
def sub (a b : Fraction) : Fraction := norm (a.num*b.den-b.num*a.den) (a.den*b.den)
def lt (a b : Fraction) : Bool := a.num*b.den < b.num*a.den
def one : Fraction := ⟨1,1⟩
def product (fs : List Fraction) : Fraction := fs.foldl mul one
end Fraction
def target : Fraction := ⟨4196191,4194304⟩
def factor (n : Nat) : Fraction := ⟨n+1,n⟩
def ceiling (n : Nat) : Fraction := ⟨n+1,n-1⟩
inductive Mode where
  | ordinary
  | parity
  | sixHoles
structure Config where
  w : Nat
  Z : Nat
  residue : Bool
  base : Fraction
  terminals : List Nat
  tailCap : Fraction
  valid : Bool
def makeConfig (w zExp : Nat) (mode : Mode) : Config :=
  let residue := match mode with | .ordinary => false | _ => true
  let Z := 2 ^ zExp
  let kmax := max 100 (Z.log2 + 13)
  let imax := max 5 ((Z.log2 + 13) / w.log2)
  let ws := (List.range (imax+1)).map (w ^ ·)
  let inv := ws.foldl (fun acc wi => acc.add ⟨1,wi⟩) (⟨0,1⟩ : Fraction)
  let infinite : Fraction := ⟨w,w-1⟩
  let raw := ((⟨2*w,(w-1)*(Z-1)⟩ : Fraction).add
      ((⟨2,1⟩ : Fraction).mul (infinite.sub inv))).add
      ((⟨2,2^kmax⟩ : Fraction).mul inv)
  let correction : Fraction := match mode with
    | .ordinary => ⟨0,1⟩
    | .parity => ⟨4,3*Z⟩
    | .sixHoles => ⟨1365,1024*Z⟩
  let tail := raw.sub correction
  let valid := w > 1 && Z > 1 && !infinite.lt inv && correction.lt raw && tail.lt Fraction.one
  let terminals := (List.range kmax).flatMap fun j => ws.filterMap fun wi =>
    let p := 2^(j+1)*wi - 1
    if WitegDonorFilter.permitted w p then some p else none
  {w, Z, residue, base := Fraction.product [factor (2^128),factor (w^32),factor (Z^2)],
   terminals, tailCap := ⟨tail.den,tail.den-tail.num⟩, valid}
def terminalCap (c : Config) (L : Nat) : Fraction :=
  c.terminals.foldl (fun acc p => if L ≤ p then acc.mul (ceiling p) else acc) c.tailCap
def candidates (c : Config) (L : Nat) (tags : List Nat) : List Pair :=
  WitegFiniteAbundance.slabCandidates L c.w tags (WitegDonorFilter.permitted c.w)
def leastTag (d : Nat) (tags : List Nat) : Nat :=
  ((tags.filter (fun q => d % q == 0)).min?).getD 0
def capacity (c : Config) (L : Nat) (tags : List Nat) : Fraction :=
  let future := (List.range 6).flatMap fun j => candidates c (L*2^j) tags
  let charged := future.filterMap fun (p,d) =>
    if 1 < d then some (p,leastTag d tags) else none
  Fraction.product (tags.map fun q =>
    let defaultFloor := min (64*L) (2*q*min L c.Z - 1)
    let floor := charged.foldl (fun acc (p,q') => if q == q' then min acc p else acc) defaultFloor
    ceiling (max L (max (2*q-1) floor)))
abbrev Count := WitegTreeTraversal.Count
abbrev consume := WitegTagConsume.consume
structure State where
  lower : Nat
  tags : List Nat
  ratio : Fraction
abbrev Decision := WitegTreeTraversal.Decision State
def dispatch (c : Config) (s : State) : Decision :=
  if !s.ratio.lt target then .lower else
  let L := WitegSlabJump.jump s.lower (s.ratio.num*target.den) (s.ratio.den*target.num)
  if (Fraction.product [s.ratio,c.base,terminalCap c L,capacity c L s.tags]).lt target then .upper
  else if (if c.residue then 2*L > 4*c.Z - 1 else L ≥ c.Z) then .cutoff
  else
    let pool := s.tags.prod
    let choices := WitegFiniteAbundance.admissibleChoices pool (candidates c L s.tags)
    .children (choices.map fun chosen =>
      let left := pool / (chosen.map Prod.snd).prod
      let (remainder, keep) := consume s.tags left
      let ps := chosen.map Prod.fst
      if remainder != 1 then none else
        some ⟨2*L, (ps++keep).mergeSort, s.ratio.mul (Fraction.product (ps.map factor))⟩)
abbrev visit (c : Config) := WitegTreeTraversal.visit (dispatch c)
def searchMode (w zExp : Nat) (mode : Mode) : Count :=
  let cfg := makeConfig w zExp mode
  if cfg.valid then visit cfg (zExp+2) ⟨2048,[31,223,607],Fraction.one⟩ else {unresolved := 1}
def search (w zExp : Nat) (residue : Bool) : Count :=
  searchMode w zExp (if residue then .parity else .ordinary)
end WitegForest
end

section
end

section
namespace WitegForest.Fraction
structure Represents (x : Fraction) (n d : Nat) : Prop where
  stored_pos : 0 < x.den
  denom_pos : 0 < d
  cross : x.num * d = n * x.den
theorem norm_rep (n d : Nat) (hd : 0 < d) : Represents (norm n d) n d := by
  let g := n.gcd d
  have gd : g ∣ d := Nat.gcd_dvd_right n d
  have gn : g ∣ n := Nat.gcd_dvd_left n d
  have ed : g * (d/g) = d := Nat.mul_div_cancel' gd
  have en : g * (n/g) = n := Nat.mul_div_cancel' gn
  have nz : 0 < d/g := by
    by_cases h : d/g = 0
    · rw [h, Nat.mul_zero] at ed
      omega
    · exact Nat.pos_of_ne_zero h
  refine ⟨nz, hd, ?_⟩
  change n/g * d = n * (d/g)
  calc
    n/g * d = n/g * (g * (d/g)) := congrArg (n/g * ·) ed.symm
    _ = (g * (n/g)) * (d/g) := by ac_rfl
    _ = n * (d/g) := by rw [en]
theorem transfer {x : Fraction} {a b n d : Nat} (h : Represents x a b)
    (hd : 0 < d) (eq : a*d = n*b) : Represents x n d := by
  refine ⟨h.stored_pos,hd,?_⟩
  apply Nat.eq_of_mul_eq_mul_right h.denom_pos
  calc
    x.num*d*b = (x.num*b)*d := by ac_rfl
    _ = (a*d)*x.den := by rw [h.cross]; ac_rfl
    _ = n*x.den*b := by rw [eq]; ac_rfl
theorem mul_rep {x y : Fraction} {n d m f : Nat}
    (hx : Represents x n d) (hy : Represents y m f) :
    Represents (mul x y) (n*m) (d*f) := by
  apply transfer (norm_rep _ _ (Nat.mul_pos hx.stored_pos hy.stored_pos))
    (Nat.mul_pos hx.denom_pos hy.denom_pos)
  calc
    x.num*y.num*(d*f) = (x.num*d)*(y.num*f) := by ac_rfl
    _ = n*m*(x.den*y.den) := by rw [hx.cross,hy.cross]; ac_rfl
private theorem cross_left {x y : Fraction} {n d f : Nat} (hx : Represents x n d) :
    x.num*y.den*(d*f) = (n*f)*(x.den*y.den) := by
  calc
    _ = (x.num*d)*(f*y.den) := by ac_rfl
    _ = _ := by rw [hx.cross]; ac_rfl
private theorem cross_right {x y : Fraction} {m f d : Nat} (hy : Represents y m f) :
    y.num*x.den*(d*f) = (m*d)*(x.den*y.den) := by
  calc
    _ = (y.num*f)*(x.den*d) := by ac_rfl
    _ = _ := by rw [hy.cross]; ac_rfl
theorem add_rep {x y : Fraction} {n d m f : Nat}
    (hx : Represents x n d) (hy : Represents y m f) :
    Represents (add x y) (n*f+m*d) (d*f) := by
  apply transfer (norm_rep _ _ (Nat.mul_pos hx.stored_pos hy.stored_pos))
    (Nat.mul_pos hx.denom_pos hy.denom_pos)
  rw [Nat.add_mul,Nat.add_mul,cross_left hx,cross_right hy]
theorem sub_rep {x y : Fraction} {n d m f : Nat}
    (hx : Represents x n d) (hy : Represents y m f) :
    Represents (sub x y) (n*f-m*d) (d*f) := by
  apply transfer (norm_rep _ _ (Nat.mul_pos hx.stored_pos hy.stored_pos))
    (Nat.mul_pos hx.denom_pos hy.denom_pos)
  rw [Nat.sub_mul,Nat.sub_mul,cross_left hx,cross_right hy]
theorem lt_iff {x y : Fraction} {n d m f : Nat}
    (hx : Represents x n d) (hy : Represents y m f) :
    lt x y = true ↔ n*f < m*d := by
  change decide (x.num*y.den < y.num*x.den) = true ↔ _
  rw [decide_eq_true_eq]
  have stored := Nat.mul_pos hx.stored_pos hy.stored_pos
  have reference := Nat.mul_pos hx.denom_pos hy.denom_pos
  constructor
  · intro h
    have lift := Nat.mul_lt_mul_of_pos_right h reference
    rw [cross_left hx,cross_right hy] at lift
    exact Nat.lt_of_mul_lt_mul_right lift
  · intro h
    have lift := Nat.mul_lt_mul_of_pos_right h stored
    rw [← cross_left hx,← cross_right hy] at lift
    exact Nat.lt_of_mul_lt_mul_right lift
private theorem fold_product_rep (xs : List Fraction) (acc : Fraction) (n d : Nat)
    (accRep : Represents acc n d) (pos : ∀ x ∈ xs, 0 < x.den) :
    Represents (xs.foldl mul acc) (n*(xs.map Fraction.num).prod) (d*(xs.map Fraction.den).prod) := by
  induction xs generalizing acc n d with
  | nil => simpa using accRep
  | cons x xs ih =>
    have xp := pos x (by simp)
    have own : Represents x x.num x.den := ⟨xp, xp, rfl⟩
    have next := ih (mul acc x) (n*x.num) (d*x.den) (mul_rep accRep own)
      (fun y hy => pos y (List.mem_cons_of_mem _ hy))
    simpa only [List.foldl_cons, List.map_cons, List.prod_cons, Nat.mul_assoc] using next
theorem product_rep (xs : List Fraction) (pos : ∀ x ∈ xs, 0 < x.den) :
    Represents (product xs) (xs.map Fraction.num).prod (xs.map Fraction.den).prod := by
  have oneRep : Represents one 1 1 := ⟨by decide, by decide, rfl⟩
  simpa only [product, Nat.one_mul] using fold_product_rep xs one 1 1 oneRep pos
end WitegForest.Fraction
end

section
namespace WitegForest.Fraction
def value (x : Fraction) : Rat := mkRat x.num x.den
theorem value_eq_mkRat {x : Fraction} {n d : Nat} (h : Represents x n d) :
    value x = mkRat n d := by
  apply (Rat.mkRat_eq_iff (Nat.ne_of_gt h.stored_pos) (Nat.ne_of_gt h.denom_pos)).mpr
  simpa only [Int.natCast_mul] using congrArg (fun a : Nat => (a : Int)) h.cross
theorem value_eq_div (x : Fraction) : value x = (x.num : Rat) / x.den := by
  exact Rat.mkRat_eq_div _ _
theorem value_mul {x y : Fraction} (hx : 0 < x.den) (hy : 0 < y.den) :
    value (mul x y) = value x * value y := by
  have eq := value_eq_mkRat (mul_rep (n := x.num) (d := x.den) (m := y.num) (f := y.den)
    ⟨hx,hx,rfl⟩ ⟨hy,hy,rfl⟩)
  unfold value at *
  simpa only [Rat.mkRat_mul_mkRat, Int.natCast_mul] using eq
theorem value_lt {x y : Fraction} (hx : 0 < x.den) (hy : 0 < y.den) :
    lt x y = true ↔ value x < value y := by
  rw [lt_iff (n := x.num) (d := x.den) (m := y.num) (f := y.den)
    ⟨hx,hx,rfl⟩ ⟨hy,hy,rfl⟩]
  rw [value_eq_div,value_eq_div]
  have bp := Rat.natCast_pos.mpr hx
  have dp := Rat.natCast_pos.mpr hy
  rw [← Rat.mul_lt_mul_right (Rat.mul_pos bp dp)]
  have left : (x.num : Rat) / x.den * ((x.den : Rat) * y.den) = (x.num : Rat) * y.den := by
    rw [← Rat.mul_assoc, Rat.div_mul_cancel (Rat.ne_of_gt bp)]
  have right : (y.num : Rat) / y.den * ((x.den : Rat) * y.den) = (y.num : Rat) * x.den := by
    rw [Rat.mul_comm (x.den : Rat) (y.den : Rat), ← Rat.mul_assoc, Rat.div_mul_cancel (Rat.ne_of_gt dp)]
  rw [left,right,← Rat.natCast_mul,← Rat.natCast_mul,Rat.natCast_lt_natCast]
def ratProduct : List Fraction → Rat
  | [] => 1
  | x :: xs => value x * ratProduct xs
theorem value_product (xs : List Fraction) (pos : ∀ x ∈ xs, 0 < x.den) :
    value (product xs) = ratProduct xs := by
  rw [value_eq_mkRat (product_rep xs pos)]
  induction xs with
  | nil => decide +kernel
  | cons x xs ih =>
    have h := ih (fun y hy => pos y (List.mem_cons_of_mem _ hy))
    simp only [List.map_cons, List.prod_cons, ratProduct, ← h, value, Rat.mkRat_mul_mkRat, Int.natCast_mul]
end WitegForest.Fraction
end

section
namespace WitegTerminalDyadicBound
open WitegForest
def bound (x : Nat) : Fraction := ⟨x, x-4⟩
def cost (x : Nat) : Fraction := ⟨x, x-2⟩
private theorem value_le {n d a b : Nat} (hd : 0 < d) (hb : 0 < b)
    (h : n*b ≤ a*d) : Fraction.value ⟨n,d⟩ ≤ Fraction.value ⟨a,b⟩ := by
  apply Rat.not_lt.mp
  intro back
  have inv := (Fraction.value_lt hb hd).2 back
  change decide (a*d < n*b) = true at inv
  exact Nat.not_lt_of_ge h (of_decide_eq_true inv)
private theorem single (x : Nat) (hx : 4 < x) :
    Fraction.value (cost x) * Fraction.value (bound (2*x)) ≤ Fraction.value (bound x) := by
  have h2 : 0 < x-2 := by omega
  have h4 : 0 < x-4 := by omega
  have h24 : 0 < 2*x-4 := by omega
  have raw : Fraction.value (cost x) * Fraction.value (bound (2*x)) =
      Fraction.value ⟨x*(2*x),(x-2)*(2*x-4)⟩ := by
    simp only [cost,bound,Fraction.value,Rat.mkRat_mul_mkRat,Int.natCast_mul]
  rw [raw]
  apply value_le (Nat.mul_pos h2 h24) h4
  let t := x-4
  have eq : x = t+4 := by dsimp [t]; omega
  have a : x-2 = t+2 := by omega
  have b : 2*x-4 = 2*t+4 := by omega
  change x*(2*x)*t ≤ x*((x-2)*(2*x-4))
  rw [a,b, Nat.mul_assoc]
  apply Nat.mul_le_mul_left
  rw [eq]
  simp only [Nat.mul_add,Nat.add_mul]
  rw [Nat.mul_comm t (2*t)]
  omega
private theorem major_one {x : Nat} (hx : 4 < x) : 1 ≤ Fraction.value (bound x) := by
  change Fraction.value ⟨1,1⟩ ≤ Fraction.value ⟨x,x-4⟩
  apply value_le (by decide) (by omega)
  simp
private theorem doubling {x : Nat} (hx : 4 < x) :
    Fraction.value (bound (2*x)) ≤ Fraction.value (bound x) := by
  apply value_le (by omega) (by omega)
  let t := x-4
  have eq : x = t+4 := by dsimp [t]; omega
  have b : 2*x-4 = 2*t+4 := by omega
  change (2*x)*t ≤ x*(2*x-4)
  rw [b,eq]
  simp only [Nat.add_mul,Nat.mul_add]
  rw [Nat.mul_comm t (2*t)]
  omega
def tailProduct (keep : Nat → Bool) : Nat → Nat → Rat
  | 0, _ => 1
  | n+1, x =>
    if keep x then Fraction.value (cost x) * tailProduct keep n (2*x)
    else tailProduct keep n (2*x)
theorem tailProduct_le (keep : Nat → Bool) (n x : Nat) (hx : 4 < x) :
    tailProduct keep n x ≤ Fraction.value (bound x) := by
  induction n generalizing x with
  | zero => exact major_one hx
  | succ n ih =>
    have h := ih (2*x) (by omega)
    rw [tailProduct]
    split
    · apply Rat.le_trans _ (single x hx)
      apply Rat.mul_le_mul_of_nonneg_left h
      change Fraction.value ⟨0,1⟩ ≤ Fraction.value ⟨x,x-2⟩
      apply value_le (by decide) (by omega)
      simp
    · exact Rat.le_trans h (doubling hx)
end WitegTerminalDyadicBound
end

section
end

section
namespace WitegForest
private def priced (L : Nat) (ps : List Nat) : List Fraction :=
  (ps.filter (fun p => decide (L ≤ p))).map ceiling
private theorem terminal_fold (L : Nat) (hL : 2 ≤ L) (ps : List Nat) (start : Fraction)
    (pos : 0 < start.den) :
    let out := ps.foldl (fun acc p => if L ≤ p then acc.mul (ceiling p) else acc) start
    0 < out.den ∧ Fraction.value out = Fraction.value start * Fraction.ratProduct (priced L ps) := by
  induction ps generalizing start with
  | nil => simp [priced,Fraction.ratProduct,pos]
  | cons p ps ih =>
    by_cases hp : L ≤ p
    · have pd : 0 < (ceiling p).den := by change 0 < p-1; omega
      have pnext := (Fraction.mul_rep (n := start.num) (d := start.den)
        (m := (ceiling p).num) (f := (ceiling p).den) ⟨pos,pos,rfl⟩ ⟨pd,pd,rfl⟩).stored_pos
      have next := ih (start.mul (ceiling p)) pnext
      simpa only [List.foldl_cons,if_pos hp,priced,List.filter_cons,decide_eq_true hp,
        if_true,List.map_cons,Fraction.ratProduct,Fraction.value_mul pos pd,Rat.mul_assoc] using next
    · simpa only [List.foldl_cons,if_neg hp,priced,List.filter_cons,decide_eq_false hp, reduceCtorEq, if_false] using ih start pos
theorem terminalCap_value (c : Config) {L : Nat} (hL : 2 ≤ L) (pos : 0 < c.tailCap.den) :
    0 < (terminalCap c L).den ∧ Fraction.value (terminalCap c L) =
      Fraction.value c.tailCap * Fraction.ratProduct
        ((c.terminals.filter (fun p => decide (L ≤ p))).map ceiling) :=
  terminal_fold L hL c.terminals c.tailCap pos
end WitegForest
end

section
namespace WitegFiniteAbundance
theorem recover_slab_exponent {L v p k : Nat} (hv : 0 < v) (hk : 0 < k)
    (form : p + 1 = 2 ^ k * v) (lo : L ≤ p) (hi : p < 2 * L) :
    slabExponent L v = k := by
  cases k with
  | zero => omega
  | succ j =>
    have expand : 2 ^ (j+1) * v = 2 * (2 ^ j * v) := by
      rw [Nat.pow_succ]
      ac_rfl
    have lower : 2 ^ j * v ≤ L := by omega
    have upper : L < 2 ^ (j+1) * v := by omega
    have hl := (Nat.le_div_iff_mul_le hv).2 lower
    have hr := (Nat.div_lt_iff_lt_mul hv).2 upper
    have hpos := Nat.two_pow_pos j
    have heq := (Nat.log2_eq_iff (by omega : L / v ≠ 0)).2 (And.intro hl hr)
    simp [slabExponent, heq]
theorem odd_part_lt_slab {L v p k : Nat} (hw : 0 < k) (hL : L % 2 = 0)
    (hv : v % 2 = 1) (form : p + 1 = 2 ^ k * v) (hi : p < 2 * L) :
    v < L := by
  have htwo : 2 ≤ 2^k := Nat.pow_le_pow_right (n := 2) (by decide) hw
  have lower := Nat.mul_le_mul_right v htwo
  omega
theorem recover_slab_candidate {L v p k : Nat} (hv : 0 < v) (hk : 0 < k)
    (form : p + 1 = 2 ^ k * v) (lo : L ≤ p) (hi : p < 2 * L) :
    2 ^ slabExponent L v * v - 1 = p := by
  rw [recover_slab_exponent hv hk form lo hi, ← form]
  omega
theorem sublist_product_mem {tags chosen : List Nat} (sub : chosen.Sublist tags)
    (positive : ∀ t ∈ tags, 0 < t) {L : Nat} (small : chosen.prod < L) :
    chosen.prod ∈ tagProducts L tags := by
  induction sub with
  | slnil => simp [tagProducts]
  | cons q h ih =>
    apply List.mem_append_left
    exact ih (fun t ht => positive t (List.mem_cons_of_mem _ ht)) small
  | @cons_cons xs ys q h ih =>
    have hq := positive q (by simp)
    have bound : xs.prod ≤ q * xs.prod := by
      simpa using Nat.mul_le_mul_right xs.prod hq
    have hxs := ih (fun t ht => positive t (List.mem_cons_of_mem _ ht))
      (Nat.lt_of_le_of_lt bound small)
    apply List.mem_append_right
    apply List.mem_filter.mpr
    exact ⟨List.mem_map.mpr ⟨xs.prod, hxs, rfl⟩, decide_eq_true small⟩
theorem abundance_gap_minimum {x y p : Nat} (below : x < y)
    (can_extend : x * (p + 1) < y * p) : x / (y - x) + 1 ≤ p := by
  have decomp : y * p = x * p + (y-x)*p := by
    rw [← Nat.add_mul, Nat.add_sub_of_le (Nat.le_of_lt below)]
  rw [Nat.mul_succ, decomp] at can_extend
  have strict : x < p * (y - x) := by
    rw [Nat.mul_comm]
    omega
  exact (Nat.div_lt_iff_lt_mul (by omega : 0 < y - x)).2 strict
theorem divisor_sublist {tags : List Nat} (positive : ∀ t ∈ tags, 0 < t)
    (prime : ∀ t ∈ tags, ∀ d, d ∣ t → d = 1 ∨ d = t) {m : Nat}
    (divides : m ∣ tags.prod) : ∃ xs : List Nat, xs.Sublist tags ∧ xs.prod = m := by
  induction tags generalizing m with
  | nil =>
    have one : m = 1 := Nat.eq_one_of_dvd_one divides
    exact ⟨[], .slnil, one.symm⟩
  | cons q qs ih =>
    have hq := positive q (by simp)
    have pos' : ∀ t ∈ qs, 0 < t := fun t ht => positive t (List.mem_cons_of_mem _ ht)
    have pr' : ∀ t ∈ qs, ∀ d, d ∣ t → d = 1 ∨ d = t :=
      fun t ht => prime t (List.mem_cons_of_mem _ ht)
    rcases prime q (by simp) _ (Nat.gcd_dvd_right m q) with hc | hg
    · have cop : Nat.Coprime m q := hc
      obtain ⟨xs,sub,eq⟩ := ih pos' pr' (cop.dvd_of_dvd_mul_left divides)
      exact ⟨xs, .cons _ sub, eq⟩
    · have hqm := Nat.gcd_dvd_left m q
      rw [hg] at hqm
      obtain ⟨k, rfl⟩ := hqm
      obtain ⟨xs,sub,eq⟩ := ih pos' pr' ((Nat.mul_dvd_mul_iff_left hq).mp divides)
      exact ⟨q :: xs, .cons_cons _ sub, by rw [List.prod_cons,eq]⟩
theorem divisor_mem_tagProducts {tags : List Nat} (positive : ∀ t ∈ tags, 0 < t)
    (prime : ∀ t ∈ tags, ∀ d, d ∣ t → d = 1 ∨ d = t) {m L : Nat}
    (divides : m ∣ tags.prod) (small : m < L) : m ∈ tagProducts L tags := by
  obtain ⟨xs,sub,rfl⟩ := divisor_sublist positive prime divides
  exact sublist_product_mem sub positive small
theorem advance_tag_ledger {pool used remaining newVertices later : Nat}
    (used_pos : 0 < used) (disjoint : Nat.Coprime used (newVertices * later))
    (ledger : used * remaining ∣ pool * (newVertices * later)) :
    used ∣ pool ∧ remaining ∣ ((pool / used) * newVertices) * later := by
  have can_pay : used ∣ pool := disjoint.dvd_of_dvd_mul_right
    (Nat.dvd_trans (Nat.dvd_mul_right _ _) ledger)
  refine ⟨can_pay, ?_⟩
  apply (Nat.mul_dvd_mul_iff_left used_pos).mp
  calc
    used * remaining ∣ pool * (newVertices * later) := ledger
    _ = (used * (pool / used)) * (newVertices * later) := by rw [Nat.mul_div_cancel' can_pay]
    _ = used * (((pool / used) * newVertices) * later) := by ac_rfl
theorem costs_coprime_vertices {L : Nat} {costs vertices : List Nat}
    (small : ∀ d ∈ costs, 0 < d ∧ d < L)
    (large : ∀ q ∈ vertices, L ≤ q)
    (prime : ∀ q ∈ vertices, ∀ d, d ∣ q → d = 1 ∨ d = q) :
    Nat.Coprime costs.prod vertices.prod := by
  have single (d : Nat) (hd : d ∈ costs) : Nat.Coprime d vertices.prod := by
    induction vertices with
    | nil => simp
    | cons q qs ih =>
      have gd := Nat.gcd_dvd_right d q
      have hp := prime q (by simp) _ gd
      have hqd : ¬ q ∣ d := by
        intro h
        have := Nat.le_of_dvd (small d hd).1 h
        have := large q (by simp)
        have := (small d hd).2
        omega
      have cop : Nat.Coprime d q := by
        rcases hp with h|h
        · exact h
        · exact False.elim (hqd (h ▸ Nat.gcd_dvd_left d q))
      exact cop.mul_right (ih (fun r hr => large r (List.mem_cons_of_mem _ hr))
        (fun r hr => prime r (List.mem_cons_of_mem _ hr)))
  induction costs with
  | nil => simp
  | cons d ds ih =>
    exact (single d (by simp)).mul_left
      (ih (fun r hr => small r (List.mem_cons_of_mem _ hr))
          (fun r hr => single r (List.mem_cons_of_mem _ hr)))
theorem slabCandidates_complete {L w d i p k : Nat} {tags : List Nat} {permit : Nat → Bool}
    (evenL : L % 2 = 0) (hw : 2 ≤ w) (hd : 0 < d) (hk : 0 < k)
    (oddPart : (w^i*d) % 2 = 1) (form : p+1 = 2^k * (w^i*d))
    (lo : L ≤ p) (hi : p < 2*L) (allowed : permit p = true)
    (positive : ∀ t ∈ tags, 0 < t)
    (prime : ∀ t ∈ tags, ∀ a, a ∣ t → a=1 ∨ a=t) (paid : d ∣ tags.prod) :
    (p,d) ∈ slabCandidates L w tags permit := by
  have pw : 0 < w^i := Nat.pow_pos (by omega)
  have pv : 0 < w^i*d := Nat.mul_pos pw hd
  have vs := odd_part_lt_slab hk evenL oddPart form hi
  have dz : d ≤ w^i*d := by simpa using Nat.mul_le_mul_right d pw
  have idx : i < L.log2 + 1 := by
    have step : w^i ≤ w^i*d := by simpa using Nat.mul_le_mul_left (w^i) hd
    have low := Nat.pow_le_pow_left hw i
    have logs : i ≤ L.log2 := (Nat.le_log2 (by omega)).2 (by omega)
    omega
  have candidate := recover_slab_candidate pv hk form lo hi
  apply List.mem_flatMap.mpr
  refine ⟨d, divisor_mem_tagProducts positive prime paid (by omega), ?_⟩
  apply List.mem_filterMap.mpr
  exact ⟨i, List.mem_range.mpr idx, by simp [candidate,vs,lo,hi,allowed]⟩
private theorem sublist_mem_selections {α : Type} {xs ys : List α} (h : xs.Sublist ys) :
    xs ∈ selections ys := by
  induction h with
  | slnil => simp [selections]
  | cons x _ ih => exact List.mem_append_left _ ih
  | cons_cons x _ ih => exact List.mem_append_right _ (List.mem_map.mpr ⟨_, ih, rfl⟩)
theorem selection_preserves_ledger {pool L remainingCost : Nat}
    {candidates chosen : List (Nat × Nat)} {later : List Nat}
    (selection : chosen.Sublist candidates)
    (small : ∀ d ∈ chosen.map Prod.snd, 0 < d ∧ d < L)
    (large : ∀ q ∈ chosen.map Prod.fst ++ later, L ≤ q)
    (prime : ∀ q ∈ chosen.map Prod.fst ++ later, ∀ d, d ∣ q → d = 1 ∨ d = q)
    (ledger : (chosen.map Prod.snd).prod * remainingCost ∣
      pool * ((chosen.map Prod.fst).prod * later.prod)) :
    chosen ∈ admissibleChoices pool candidates ∧
    remainingCost ∣ ((pool / (chosen.map Prod.snd).prod) * (chosen.map Prod.fst).prod) * later.prod := by
  have disjoint := costs_coprime_vertices small large prime
  rw [List.prod_append] at disjoint
  have pos : 0 < (chosen.map Prod.snd).prod :=
    List.prod_pos_iff_forall_pos_nat.mpr (fun d hd => (small d hd).1)
  obtain ⟨paid, follows⟩ := advance_tag_ledger pos disjoint ledger
  exact ⟨List.mem_filter.mpr ⟨sublist_mem_selections selection, decide_eq_true paid⟩, follows⟩
end WitegFiniteAbundance
end

section
namespace WitegResidualDonors
theorem factor_allocation (cost : Nat → Nat) {pending pool : List Nat}
    (distinct : pending.Nodup) (positive : ∀ p ∈ pending, 0 < cost p)
    (primeSize : ∀ q ∈ pool, 2 ≤ q)
    (irreducible : ∀ q ∈ pool, ∀ d, d ∣ q → d = 1 ∨ d = q)
    (ledger : (pending.map cost).prod ∣ pool.prod) :
    ∃ (factors : Nat → List Nat) (unused : List Nat),
      ((pending.flatMap factors) ++ unused).Perm pool ∧
      ∀ p ∈ pending, (factors p).prod = cost p := by
  induction pending generalizing pool with
  | nil => exact ⟨fun _ => [], pool, by simp, by simp⟩
  | cons p ps ih =>
    have tailDistinct := List.nodup_cons.mp distinct
    have tailPos (t : Nat) (ht : t ∈ ps) := positive t (List.mem_cons_of_mem p ht)
    have ledger' : cost p * (ps.map cost).prod ∣ pool.prod := ledger
    obtain ⟨paid, part, eq⟩ := WitegFiniteAbundance.divisor_sublist
      (fun q hq => Nat.lt_of_lt_of_le (by decide : 0 < 2) (primeSize q hq))
      irreducible (Nat.dvd_trans (Nat.dvd_mul_right _ _) ledger')
    obtain ⟨rest, split⟩ := part.exists_perm_append
    have remMem (q : Nat) (hq : q ∈ rest) : q ∈ pool :=
      split.symm.mem_iff.mp (List.mem_append_right _ hq)
    have productEq : pool.prod = cost p * rest.prod := by
      simpa only [List.prod_append, eq] using split.prod_nat
    rw [productEq] at ledger'
    have tailLedger := (Nat.mul_dvd_mul_iff_left (positive p (by simp))).mp ledger'
    obtain ⟨later, unused, order, costs⟩ := ih tailDistinct.2 tailPos
      (fun q hq => primeSize q (remMem q hq)) (fun q hq => irreducible q (remMem q hq)) tailLedger
    let assign (q : Nat) := if q = p then paid else later q
    have tailAgree (q : Nat) (hq : q ∈ ps) : assign q = later q := by
      have ne : q ≠ p := fun e => tailDistinct.1 (e ▸ hq)
      simp [assign, ne]
    have flat : ps.flatMap assign = ps.flatMap later := congrArg List.flatten (List.map_congr_left tailAgree)
    refine ⟨assign, unused, ?_, ?_⟩
    · simpa only [List.flatMap_cons, flat, show assign p = paid by simp [assign], List.append_assoc] using
        (order.append_left paid).trans split.symm
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | hr
      · simpa [assign] using eq
      · rw [tailAgree q hr]
        exact costs q hr
end WitegResidualDonors
end

section
namespace WitegSixSlabFloor
open WitegFiniteAbundance
def slabStarts (L : Nat) : List Nat := [L, 2*L, 4*L, 8*L, 16*L, 32*L]
def sixCandidates (L w : Nat) (tags : List Nat) (permit : Nat → Bool) : List (Nat × Nat) :=
  (slabStarts L).flatMap (fun a => slabCandidates a w tags permit)
def pays (tags : List Nat) (q d : Nat) : Bool :=
  decide (1 < d) && tags.contains q && decide (q ∣ d) &&
    tags.all (fun t => decide (t ∣ d → q ≤ t))
theorem pays_iff {tags : List Nat} {q d : Nat} :
    pays tags q d = true ↔ 1 < d ∧ q ∈ tags ∧ q ∣ d ∧ ∀ t ∈ tags, t ∣ d → q ≤ t := by
  simp [pays, and_assoc, Decidable.imp_iff_not_or]
def cutoff (L Z q : Nat) : Nat := min (64*L) (2*q*min L Z - 1)
def tagFloor (L Z w : Nat) (tags : List Nat) (permit : Nat → Bool) (q : Nat) : Nat :=
  let donors := (sixCandidates L w tags permit).filter (fun pair => pays tags q pair.2)
  (donors.map Prod.fst).foldr Nat.min (cutoff L Z q)
private theorem fold_min_base (xs : List Nat) (a : Nat) : xs.foldr Nat.min a ≤ a := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons n ns ih => exact Nat.le_trans (Nat.min_le_right ..) ih
private theorem fold_min_member {xs : List Nat} {a n : Nat} (h : n ∈ xs) :
    xs.foldr Nat.min a ≤ n := by
  induction xs with
  | nil => simp at h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.min_le_left ..
    · exact Nat.le_trans (Nat.min_le_right ..) (ih h)
theorem tagFloor_le_cutoff {L Z w q : Nat} {tags : List Nat} {permit : Nat → Bool} :
    tagFloor L Z w tags permit q ≤ cutoff L Z q := fold_min_base ..
theorem tagFloor_le_candidate {L Z w q p d : Nat} {tags : List Nat} {permit : Nat → Bool}
    (mem : (p,d) ∈ sixCandidates L w tags permit) (charged : pays tags q d = true) :
    tagFloor L Z w tags permit q ≤ p := by
  apply fold_min_member
  exact List.mem_map.mpr ⟨(p,d), List.mem_filter.mpr ⟨mem, charged⟩, rfl⟩
private theorem slab_cover {p L : Nat} (lo : L ≤ p) (hi : p < 64*L) :
    ∃ a ∈ slabStarts L, a ≤ p ∧ p < 2*a := by
  by_cases h1 : p < 2*L
  · exact ⟨L, by simp [slabStarts], lo, h1⟩
  by_cases h2 : p < 4*L
  · exact ⟨2*L, by simp [slabStarts], by omega, by omega⟩
  by_cases h3 : p < 8*L
  · exact ⟨4*L, by simp [slabStarts], by omega, by omega⟩
  by_cases h4 : p < 16*L
  · exact ⟨8*L, by simp [slabStarts], by omega, by omega⟩
  by_cases h5 : p < 32*L
  · exact ⟨16*L, by simp [slabStarts], by omega, by omega⟩
  exact ⟨32*L, by simp [slabStarts], by omega, by omega⟩
private theorem slab_even {L a : Nat} (hL : L % 2 = 0) (ha : a ∈ slabStarts L) : a % 2 = 0 := by
  simp only [slabStarts, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
theorem sixCandidates_complete {L w d i p k : Nat} {tags : List Nat} {permit : Nat → Bool}
    (evenL : L % 2 = 0) (hw : 2 ≤ w) (hd : 0 < d) (hk : 0 < k)
    (oddPart : (w^i*d) % 2 = 1) (form : p+1 = 2^k * (w^i*d))
    (lo : L ≤ p) (hi : p < 64*L) (allowed : permit p = true)
    (positive : ∀ t ∈ tags, 0 < t)
    (prime : ∀ t ∈ tags, ∀ a, a ∣ t → a=1 ∨ a=t) (paid : d ∣ tags.prod) :
    (p,d) ∈ sixCandidates L w tags permit := by
  obtain ⟨a,ha,al,au⟩ := slab_cover lo hi
  exact List.mem_flatMap.mpr ⟨a,ha,slabCandidates_complete (slab_even evenL ha) hw hd hk
    oddPart form al au allowed positive prime paid⟩
theorem tagFloor_sound {L Z w q p : Nat} {tags : List Nat} {permit : Nat → Bool}
    (evenL : L % 2 = 0) (hw : 2 ≤ w) (lo : L ≤ p)
    (positive : ∀ t ∈ tags, 0 < t)
    (prime : ∀ t ∈ tags, ∀ a, a ∣ t → a=1 ∨ a=t)
    (inside : p < cutoff L Z q →
      ∃ d i k : Nat, pays tags q d = true ∧ 0 < k ∧ (w^i*d) % 2 = 1 ∧
        p+1 = 2^k * (w^i*d) ∧ permit p = true ∧ d ∣ tags.prod) :
    tagFloor L Z w tags permit q ≤ p := by
  by_cases h : p < cutoff L Z q
  · obtain ⟨d,i,k,hpay,hk,odd,form,allowed,paid⟩ := inside h
    have hd := (pays_iff.mp hpay).1
    have hi := Nat.lt_of_lt_of_le h (Nat.min_le_left ..)
    exact tagFloor_le_candidate (sixCandidates_complete evenL hw (by omega) hk odd form lo hi
      allowed positive prime paid) hpay
  · exact Nat.le_trans tagFloor_le_cutoff (by omega)
theorem cutoff_le_of_large_factor {L Z q p u : Nat} (hu : min L Z ≤ u)
    (divides : 2*q*u ∣ p+1) : cutoff L Z q ≤ p := by
  have l := Nat.mul_le_mul_left (2*q) hu
  have r := Nat.le_of_dvd (by omega : 0 < p+1) divides
  exact Nat.le_trans (Nat.min_le_right ..) (by omega)
theorem tagFloor_le_of_large_factor {L Z w q p u : Nat} {tags : List Nat} {permit : Nat → Bool}
    (hu : min L Z ≤ u) (divides : 2*q*u ∣ p+1) : tagFloor L Z w tags permit q ≤ p :=
  Nat.le_trans tagFloor_le_cutoff (cutoff_le_of_large_factor hu divides)
theorem capacity_floor_le {L Z w q p : Nat} {tags : List Nat} {permit : Nat → Bool}
    (lo : L ≤ p) (divides : 2*q ∣ p+1) (floored : tagFloor L Z w tags permit q ≤ p) :
    max (max L (2*q-1)) (tagFloor L Z w tags permit q) ≤ p := by
  have := Nat.le_of_dvd (by omega : 0 < p+1) divides
  omega
theorem covered_capacity_floor {L Z w q p : Nat} {tags : List Nat} {permit : Nat → Bool}
    (evenL : L % 2 = 0) (hw : 2 ≤ w) (lo : L ≤ p)
    (positive : ∀ t ∈ tags, 0 < t)
    (prime : ∀ t ∈ tags, ∀ a, a ∣ t → a=1 ∨ a=t)
    (cover : (∃ u, min L Z ≤ u ∧ 2*q*u ∣ p+1) ∨
      ∃ d i k : Nat, pays tags q d = true ∧ 0 < k ∧ (w^i*d) % 2 = 1 ∧
        p+1 = 2^k * (w^i*d) ∧ permit p = true ∧ d ∣ tags.prod) :
    max (max L (2*q-1)) (tagFloor L Z w tags permit q) ≤ p := by
  rcases cover with ⟨u,hu,divides⟩ | represented
  · exact capacity_floor_le lo (Nat.dvd_trans (Nat.dvd_mul_right (2*q) u) divides)
      (tagFloor_le_of_large_factor hu divides)
  · apply capacity_floor_le lo _ (tagFloor_sound evenL hw lo positive prime (fun _ => represented))
    obtain ⟨d,i,k,hpay,hk,_,form,_,_⟩ := represented
    obtain ⟨b,rfl⟩ := (pays_iff.mp hpay).2.2.1
    cases k with
    | zero => omega
    | succ j =>
      refine ⟨2^j*(w^i*b), ?_⟩
      rw [form, Nat.pow_succ]
      ac_rfl
end WitegSixSlabFloor
end

section
namespace WitegLeastDonor
open WitegSixSlabFloor
private theorem dvd_prod_mem {q : Nat} {xs : List Nat} (h : q ∈ xs) : q ∣ xs.prod := by
  rw [(List.perm_cons_erase h).prod_nat, List.prod_cons]
  exact Nat.dvd_mul_right ..
private theorem prime_in_block {xs : List Nat} {q : Nat} (hq : 2 ≤ q)
    (isPrime : ∀ d, d ∣ q → d = 1 ∨ d = q)
    (sizes : ∀ t ∈ xs, 2 ≤ t)
    (primes : ∀ t ∈ xs, ∀ d, d ∣ t → d = 1 ∨ d = t)
    (dvd : q ∣ xs.prod) : q ∈ xs := by
  obtain ⟨block, part, value⟩ := WitegFiniteAbundance.divisor_sublist
    (fun t ht => Nat.lt_of_lt_of_le (by decide : 0 < 2) (sizes t ht)) primes dvd
  cases block with
  | nil => simp at value; omega
  | cons x rest =>
    have xm := part.subset (show x ∈ x :: rest by simp)
    have xd : x ∣ q := by rw [← value,List.prod_cons]; exact Nat.dvd_mul_right ..
    rcases isPrime x xd with h | h
    · have := sizes x xm; omega
    · exact h ▸ xm
private theorem sep_product (d : Nat) (pending : List Nat)
    (primes : ∀ q ∈ pending, ∀ t, t ∣ q → t = 1 ∨ t = q)
    (absent : ∀ q ∈ pending, ¬ q ∣ d) : Nat.Coprime d pending.prod := by
  induction pending with
  | nil => simp
  | cons q qs ih =>
    have cop : Nat.Coprime d q := by
      rcases primes q (by simp) _ (Nat.gcd_dvd_right d q) with one|eq
      · exact one
      · exact False.elim (absent q (by simp) (eq ▸ Nat.gcd_dvd_left d q))
    exact cop.mul_right (ih (fun t ht => primes t (List.mem_cons_of_mem _ ht))
      (fun t ht => absent t (List.mem_cons_of_mem _ ht)))
noncomputable def pick (pending block : List Nat) : Option Nat :=
  (block.filter (fun t => pending.contains t)).min?.or block.min?
private theorem pick_mem {pending block : List Nat} {q : Nat}
    (sel : pick pending block = some q) : q ∈ block := by
  unfold pick at sel
  cases e : (block.filter (fun t => pending.contains t)).min? with
  | none =>
    rw [e] at sel
    exact List.min?_mem sel
  | some r =>
    rw [e] at sel
    have hr : r = q := Option.some.inj sel
    subst r
    exact (List.mem_filter.mp (List.min?_mem e)).1
private theorem no_pick {pending block : List Nat} : pick pending block = none ↔ block = [] := by
  unfold pick
  cases e : (block.filter (fun t => pending.contains t)).min? with
  | none => simp
  | some r =>
    have h : block ≠ [] := by
      intro empty
      simp [empty] at e
    simp [h]
private theorem picked_tag {pending block : List Nat} {q : Nat}
    (sel : pick pending block = some q) (notPending : q ∉ pending) :
    (∀ t ∈ block, t ∉ pending) ∧ ∀ t ∈ block, q ≤ t := by
  unfold pick at sel
  cases e : (block.filter (fun t => pending.contains t)).min? with
  | none =>
    have empty := List.min?_eq_none_iff.mp e
    rw [e] at sel
    have least := List.min?_eq_some_iff.mp (show block.min? = some q from sel)
    refine ⟨?_,least.2⟩
    intro t ht hp
    have h : t ∈ block.filter (fun n => pending.contains n) := List.mem_filter.mpr ⟨ht,by simpa using hp⟩
    rw [empty] at h
    exact List.not_mem_nil h
  | some r =>
    rw [e] at sel
    have hr : r = q := Option.some.inj sel
    subst r
    exact False.elim (notPending (by simpa using (List.mem_filter.mp (List.min?_mem e)).2))
private theorem split_picks (pending : List Nat) (f : Nat → List Nat) (ps : List Nat) :
    ∃ left, ((ps.filterMap (fun p => pick pending (f p))) ++ left).Perm (ps.flatMap f) := by
  induction ps with
  | nil => exact ⟨[], .nil⟩
  | cons p ps ih =>
    obtain ⟨rest, split⟩ := ih
    cases e : pick pending (f p) with
    | none =>
      refine ⟨rest, ?_⟩
      rw [List.filterMap_cons,e,List.flatMap_cons,no_pick.mp e,List.nil_append]
      exact split
    | some q =>
      let heads := ps.filterMap fun t => pick pending (f t)
      let others := (f p).erase q
      have step : (heads ++ (others ++ rest)).Perm (others ++ ps.flatMap f) :=
        (List.perm_append_comm_assoc heads others rest).trans (split.append_left others)
      have move : (q :: (others ++ ps.flatMap f)).Perm (f p ++ ps.flatMap f) :=
        (List.perm_cons_erase (pick_mem e)).symm.append_right _
      exact ⟨others ++ rest, by simpa [e, heads] using (step.cons q).trans move⟩
theorem priority_allocation (cost : Nat → Nat) {tags pending : List Nat}
    (poolDistinct : (tags ++ pending).Nodup)
    (positive : ∀ p ∈ pending, 0 < cost p)
    (sizes : ∀ q ∈ tags ++ pending, 2 ≤ q)
    (prime : ∀ q ∈ tags ++ pending, ∀ d, d ∣ q → d = 1 ∨ d = q)
    (ledger : (pending.map cost).prod ∣ tags.prod * pending.prod) :
    ∃ (assign : Nat → Option Nat) (unused : List Nat),
      ((pending.filterMap assign) ++ unused).Perm (tags ++ pending) ∧
      (∀ p ∈ pending, assign p = none ↔ cost p = 1) ∧
      ∀ p ∈ pending, ∀ q, assign p = some q →
        q ∣ cost p ∧ ((q ∈ pending ∧ q ∉ tags) ∨
        (pays tags q (cost p) = true ∧ cost p ∣ tags.prod ∧
         ∀ t ∈ pending, ¬t ∣ cost p)) := by
  obtain ⟨fs, rest, ord, costEq⟩ := WitegResidualDonors.factor_allocation cost
    (List.nodup_append.mp poolDistinct).2.1 positive sizes prime
    (by simpa only [List.prod_append] using ledger)
  obtain ⟨extra, chosen⟩ := split_picks pending fs pending
  have member {p t : Nat} (hp : p ∈ pending) (ht : t ∈ fs p) : t ∈ tags ++ pending :=
    ord.mem_iff.mp (List.mem_append_left _ (List.mem_flatMap.mpr ⟨p,hp,ht⟩))
  have occurrence {p t : Nat} (hp : p ∈ pending) (ht : t ∈ tags ++ pending)
      (dvd : t ∣ cost p) : t ∈ fs p :=
    prime_in_block (sizes t ht) (prime t ht)
      (fun r hr => sizes r (member hp hr)) (fun r hr => prime r (member hp hr))
      (by simpa only [costEq p hp] using dvd)
  refine ⟨fun p => pick pending (fs p), extra ++ rest, ?_, ?_, ?_⟩
  · simpa only [List.append_assoc] using (chosen.append_right rest).trans ord
  · intro p hp
    rw [no_pick]
    have c := costEq p hp
    constructor
    · intro h; simpa only [h,List.prod_nil] using c.symm
    · intro one
      cases h : fs p with
      | nil => rfl
      | cons q qs =>
        have inBlock : q ∈ fs p := by simp [h]
        have qdvd := dvd_prod_mem inBlock
        rw [c,one] at qdvd
        have := Nat.eq_one_of_dvd_one qdvd
        have := sizes q (member hp inBlock)
        omega
  · intro p hp q h
    have inBlock := pick_mem h
    have qpool := member hp inBlock
    have qdvd : q ∣ cost p := (costEq p hp) ▸ dvd_prod_mem inBlock
    refine ⟨qdvd, ?_⟩
    by_cases future : q ∈ pending
    · exact Or.inl ⟨future, fun tag => (List.nodup_append.mp poolDistinct).2.2 q tag q future rfl⟩
    · have qtag := (List.mem_append.mp qpool).resolve_right future
      obtain ⟨absent, least⟩ := picked_tag h future
      have noFuture (t : Nat) (ht : t ∈ pending) (hd : t ∣ cost p) : False :=
        absent t (occurrence hp (List.mem_append_right _ ht) hd) ht
      have cop := sep_product (cost p) pending (fun t ht => prime t (List.mem_append_right _ ht)) noFuture
      have allDvd : cost p ∣ tags.prod * pending.prod :=
        Nat.dvd_trans (dvd_prod_mem (List.mem_map.mpr ⟨p,hp,rfl⟩)) ledger
      have size := Nat.le_trans (sizes q qpool) (Nat.le_of_dvd (positive p hp) qdvd)
      exact Or.inr ⟨pays_iff.mpr ⟨size,qtag,qdvd, fun t ht hd =>
        least t (occurrence hp (List.mem_append_left _ ht) hd)⟩, cop.dvd_of_dvd_mul_right allDvd, noFuture⟩
theorem capacity_allocation (cost : Nat → Nat) {tags pending : List Nat} {L Z w z : Nat}
    {permit : Nat → Bool} (hL : 2 ≤ L) (evenL : L % 2 = 0) (hw : 2 ≤ w)
    (poolDistinct : (tags ++ pending).Nodup)
    (positive : ∀ p ∈ pending, 0 < cost p)
    (sizes : ∀ q ∈ tags ++ pending, 2 ≤ q)
    (prime : ∀ q ∈ tags ++ pending, ∀ d, d ∣ q → d = 1 ∨ d = q)
    (ledger : (pending.map cost).prod ∣ tags.prod * pending.prod)
    (ground : ∀ p ∈ pending, L ≤ p ∧ permit p = true ∧
      ∃ k i j : Nat, 0 < k ∧ (w^i * (z^j * cost p)) % 2 = 1 ∧
        p+1 = 2^k * (w^i * (z^j * cost p)) ∧ (0 < j → min L Z ≤ z)) :
    ∃ (assign : Nat → Option Nat) (unused : List Nat),
      ((pending.filterMap assign) ++ unused).Perm (tags ++ pending) ∧
      (∀ p ∈ pending, assign p = none ↔ cost p = 1) ∧
      ∀ p ∈ pending, ∀ q, assign p = some q →
        if q ∈ tags then
          2 ≤ max (max L (2*q-1)) (tagFloor L Z w tags permit q) ∧
          max (max L (2*q-1)) (tagFloor L Z w tags permit q) ≤ p
        else 2 ≤ q ∧ 2*q ≤ p+1 := by
  obtain ⟨assign,unused,allocated,terminal,paid⟩ :=
    priority_allocation cost poolDistinct positive sizes prime ledger
  refine ⟨assign,unused,allocated,terminal,?_⟩
  intro p hp q edge
  obtain ⟨lo,allowed,k,i,j,hk,odd,form,hz⟩ := ground p hp
  obtain ⟨divides,wherePaid⟩ := paid p hp q edge
  obtain ⟨b,hb⟩ := divides
  cases k with
  | zero => omega
  | succ k =>
    rcases wherePaid with ⟨hpending,notTag⟩ | ⟨hpay,allCost,_⟩
    · rw [if_neg notTag]
      refine ⟨sizes q (List.mem_append_right _ hpending), Nat.le_of_dvd (by omega) ?_⟩
      refine ⟨2^k * (w^i * (z^j * b)), ?_⟩
      rw [form,hb,Nat.pow_succ]
      ac_rfl
    · rw [if_pos (pays_iff.mp hpay).2.1]
      refine ⟨Nat.le_trans hL (Nat.le_trans (Nat.le_max_left ..) (Nat.le_max_left ..)), ?_⟩
      apply covered_capacity_floor evenL hw lo
        (fun t ht => Nat.lt_of_lt_of_le (by decide : 0 < 2) (sizes t (List.mem_append_left _ ht)))
        (fun t ht => prime t (List.mem_append_left _ ht))
      cases j with
      | zero =>
        exact Or.inr ⟨cost p,i,k+1,hpay,hk,by simpa using odd,by simpa using form,allowed,allCost⟩
      | succ j =>
        refine Or.inl ⟨z,hz (by omega),2^k * (w^i * (z^j*b)),?_⟩
        rw [form,hb,Nat.pow_succ 2,Nat.pow_succ z]
        ac_rfl
end WitegLeastDonor
end

section
namespace WitegTagCancellation
local instance : Std.Associative (α := Rat) (· * ·) := ⟨Rat.mul_assoc⟩
local instance : Std.Commutative (α := Rat) (· * ·) := ⟨Rat.mul_comm⟩
local instance : Trans (α := Rat) (· ≤ ·) (· ≤ ·) (· ≤ ·) := ⟨Rat.le_trans⟩
def product (f : Nat → Rat) : List Nat → Rat
  | [] => 1
  | p :: ps => f p * product f ps
private theorem product_nonneg (f : Nat → Rat) (hf : ∀ p, 0 ≤ f p) (ps : List Nat) :
    0 ≤ product f ps := by
  induction ps with
  | nil => exact (by decide : (0 : Rat) ≤ 1)
  | cons p ps ih => exact Rat.mul_nonneg (hf p) ih
private theorem product_one_le (f : Nat → Rat) (hf : ∀ p, 1 ≤ f p) (ps : List Nat) :
    1 ≤ product f ps := by
  induction ps with
  | nil => exact (by decide : (1 : Rat) ≤ 1)
  | cons p ps ih =>
    have hf0 := Rat.le_trans (show (0 : Rat) ≤ 1 by decide) (hf p)
    calc
      1 ≤ f p := hf p
      _ = f p * 1 := (Rat.mul_one _).symm
      _ ≤ _ := Rat.mul_le_mul_of_nonneg_left ih hf0
private theorem product_append (f : Nat → Rat) (xs ys : List Nat) :
    product f (xs ++ ys) = product f xs * product f ys := by
  induction xs with
  | nil => simp [product]
  | cons x xs ih => simp [product, ih, Rat.mul_assoc]
private theorem product_perm (f : Nat → Rat) {xs ys : List Nat} (h : xs.Perm ys) :
    product f xs = product f ys := by
  induction h with
  | nil => rfl
  | cons x h ih => simp [product, ih]
  | swap x y xs => simp only [product]; ac_rfl
  | trans h₁ h₂ ih₁ ih₂ => exact ih₁.trans ih₂
private theorem product_mul (f g : Nat → Rat) (xs : List Nat) :
    product (fun x => f x * g x) xs = product f xs * product g xs := by
  induction xs with
  | nil => simp [product]
  | cons x xs ih =>
    simp only [product, ih]
    ac_rfl
private theorem product_le (f g : Nat → Rat) (xs : List Nat)
    (nonneg : ∀ p, 0 ≤ f p) (nonneg' : ∀ p, 0 ≤ g p) (hle : ∀ p ∈ xs, f p ≤ g p) :
    product f xs ≤ product g xs := by
  induction xs with
  | nil => exact (by decide : (1 : Rat) ≤ 1)
  | cons x xs ih =>
    have htail := ih (fun p hp => hle p (List.mem_cons_of_mem _ hp))
    change f x * product f xs ≤ g x * product g xs
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right (hle x (by simp)) (product_nonneg _ nonneg _))
      (Rat.mul_le_mul_of_nonneg_left htail (nonneg' x))
private theorem product_option (f : Nat → Rat) (assign : Nat → Option Nat) (xs : List Nat) :
    product (fun x => (assign x).elim 1 f) xs = product f (xs.filterMap assign) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [product, ih, List.filterMap_cons]
    cases h : assign x <;> simp [product, Option.elim]
theorem refined_residual (pending tags unused : List Nat)
    (assign : Nat → Option Nat) (cost abundance terminal : Nat → Rat)
    (cone : ∀ p, 1 ≤ cost p) (apos : ∀ p, 0 ≤ abundance p)
    (tpos : ∀ p, 0 ≤ terminal p)
    (allocation : ((pending.filterMap assign) ++ unused).Perm (tags ++ pending))
    (localBound : ∀ p ∈ pending,
      abundance p * cost p ≤ (assign p).elim 1 cost * terminal p) :
    product abundance pending ≤ product cost tags * product terminal pending := by
  have cpos p := Rat.le_trans (show (0 : Rat) ≤ 1 by decide) (cone p)
  have optpos p : 0 ≤ (assign p).elim 1 cost := by
    cases h : assign p with
    | none => exact (by decide : (0 : Rat) ≤ 1)
    | some q => exact cpos q
  have combined := product_le (fun p => abundance p * cost p)
    (fun p => (assign p).elim 1 cost * terminal p) pending
    (fun p => Rat.mul_nonneg (apos p) (cpos p))
    (fun p => Rat.mul_nonneg (optpos p) (tpos p)) localBound
  rw [product_mul, product_mul, product_option] at combined
  have raw := product_perm cost allocation
  rw [product_append, product_append] at raw
  have budget : product cost (pending.filterMap assign) ≤ product cost tags * product cost pending := by
    rw [← raw]
    simpa only [Rat.mul_one] using Rat.mul_le_mul_of_nonneg_left (product_one_le cost cone unused)
      (product_nonneg _ cpos (pending.filterMap assign))
  have ctot := product_one_le cost cone pending
  apply Rat.le_of_mul_le_mul_right (c := product cost pending)
  · calc
      _ ≤ _ := combined
      _ ≤ _ := Rat.mul_le_mul_of_nonneg_right budget (product_nonneg _ tpos pending)
      _ = _ := by ac_rfl
  · apply Rat.lt_of_le_of_ne (Rat.le_trans (by decide : (0 : Rat) ≤ 1) ctot)
    intro hz
    rw [← hz] at ctot
    exact (by decide : ¬ (1 : Rat) ≤ 0) ctot
end WitegTagCancellation
end

section
namespace WitegRefinedPrices
local instance : Std.Associative (α := Rat) (· * ·) := ⟨Rat.mul_assoc⟩
local instance : Std.Commutative (α := Rat) (· * ·) := ⟨Rat.mul_comm⟩
local instance : Trans (α := Rat) (· ≤ ·) (· ≤ ·) (· ≤ ·) := ⟨Rat.le_trans⟩
def cap (p : Nat) : Rat := ↑(p+1) / ↑(p-1)
def value (p : Nat) : Rat := ↑p / ↑(p-1)
def ratio (p : Nat) : Rat := ↑(p+1) / ↑p
private theorem frac_le {a b c d : Nat} (hb : 0 < b) (hd : 0 < d) (h : a*d ≤ c*b) :
    ((a : Rat) / (b : Rat)) ≤ ((c : Rat) / (d : Rat)) := by
  have bp : (0 : Rat) < b := Rat.natCast_pos.mpr hb
  have dp : (0 : Rat) < d := Rat.natCast_pos.mpr hd
  apply Rat.le_of_mul_le_mul_right (c := (b : Rat) * (d : Rat)) _ (Rat.mul_pos bp dp)
  calc
    _ = (a : Rat) * d := by rw [← Rat.mul_assoc, Rat.div_mul_cancel (Rat.ne_of_gt bp)]
    _ ≤ (c : Rat) * b := by
      simpa only [Rat.natCast_mul] using Rat.natCast_le_natCast.mpr h
    _ = _ := by
      rw [Rat.mul_comm (b : Rat) (d : Rat), ← Rat.mul_assoc,
          Rat.div_mul_cancel (Rat.ne_of_gt dp)]
theorem pay {p : Nat} (hp : 2 ≤ p) : ratio p * value p = cap p := by
  have pp : (0 : Rat) < p := Rat.natCast_pos.mpr (by omega)
  unfold ratio value cap
  rw [Rat.div_def (p : Rat), ← Rat.mul_assoc, Rat.div_mul_cancel (Rat.ne_of_gt pp)]
  rfl
theorem cap_antitone {f p : Nat} (h : 2 ≤ f) (hf : f ≤ p) : cap p ≤ cap f := by
  apply frac_le (by omega) (by omega)
  conv => lhs; rw [show p+1 = (p-1)+2 by omega, Nat.add_mul]
  conv => rhs; rw [show f+1 = (f-1)+2 by omega, Nat.add_mul, Nat.mul_comm (f-1) (p-1)]
  omega
theorem unprocessed_price {q p : Nat} (hq : 2 ≤ q) (payfloor : 2*q ≤ p+1) :
    cap p ≤ value q := by
  apply frac_le (by omega) (by omega)
  conv => lhs; rw [show p+1 = (p-1)+2 by omega, Nat.add_mul]
  conv => rhs; rw [show q = (q-1)+1 by omega, Nat.add_mul, Nat.one_mul, Nat.mul_comm (q-1) (p-1)]
  omega
theorem paid_by_tag {p f : Nat} (h : 2 ≤ f) (hfp : f ≤ p) :
    ratio p * value p ≤ cap f := by
  rw [pay (by omega)]
  exact cap_antitone h hfp
theorem paid_by_future {p q : Nat} (h : 2 ≤ q) (hqp : 2*q ≤ p+1) :
    ratio p * value p ≤ value q := by
  rw [pay (by omega)]
  exact unprocessed_price h hqp
open WitegTagCancellation
private theorem one_le_fraction {a b : Nat} (bpos : 0 < b) (order : b ≤ a) :
    1 ≤ (a : Rat) / (b : Rat) := by
  have h := frac_le (a := 1) (b := 1) (c := a) (d := b) (by decide) bpos (by simpa using order)
  have hone : (1 : Rat) / 1 = 1 := Rat.mul_inv_cancel 1 (by decide)
  simpa [hone] using h
private theorem one_le_cap {p : Nat} (hp : 2 ≤ p) : 1 ≤ cap p :=
  one_le_fraction (by omega) (by omega)
private theorem one_le_value {p : Nat} (hp : 2 ≤ p) : 1 ≤ value p :=
  one_le_fraction (by omega) (by omega)
private theorem one_le_ratio {p : Nat} (hp : 2 ≤ p) : 1 ≤ ratio p :=
  one_le_fraction (by omega) (by omega)
def cost (tags : List Nat) (floor : Nat → Nat) (q : Nat) : Rat :=
  if q ∈ tags then cap (max 2 (floor q)) else value (max 2 q)
def endpointPrice (assign : Nat → Option Nat) (p : Nat) : Rat :=
  match assign p with
  | none => cap (max 2 p)
  | some _ => 1
theorem donor_floor_bound (pending tags unused : List Nat) (assign : Nat → Option Nat)
    (floor : Nat → Nat) (separate : ∀ p ∈ pending, p ∉ tags)
    (minPrime : ∀ p ∈ pending, 2 ≤ p)
    (allocation : ((pending.filterMap assign) ++ unused).Perm (tags ++ pending))
    (bound : ∀ p ∈ pending, ∀ q, assign p = some q →
       if q ∈ tags then 2 ≤ floor q ∧ floor q ≤ p else 2 ≤ q ∧ 2*q ≤ p+1) :
    product (fun p => ratio (max 2 p)) pending ≤
      product (cost tags floor) tags * product (endpointPrice assign) pending := by
  have wone q : 1 ≤ cost tags floor q := by
    unfold cost
    split
    · exact one_le_cap (Nat.le_max_left ..)
    · exact one_le_value (Nat.le_max_left ..)
  have tpos p : 0 ≤ endpointPrice assign p := by
    unfold endpointPrice
    split
    · exact Rat.le_trans (by decide : (0 : Rat) ≤ 1) (one_le_cap (Nat.le_max_left ..))
    · decide
  apply refined_residual pending tags unused assign _ _ _ wone
    (fun p => Rat.le_trans (by decide : (0 : Rat) ≤ 1) (one_le_ratio (Nat.le_max_left ..))) tpos allocation
  intro p hp
  have hp2 := minPrime p hp
  have pCost : cost tags floor p = value p := by simp [cost, separate p hp, Nat.max_eq_right hp2]
  rw [Nat.max_eq_right hp2, pCost]
  cases h : assign p with
  | none =>
    rw [pay hp2]
    simp [endpointPrice, h, Nat.max_eq_right hp2, Option.elim]
  | some q =>
    have hbound := bound p hp q h
    simp only [Option.elim, endpointPrice, h, Rat.mul_one]
    by_cases tag : q ∈ tags
    · rw [if_pos tag] at hbound
      simp only [cost, if_pos tag, Nat.max_eq_right hbound.1]
      exact paid_by_tag hbound.1 hbound.2
    · rw [if_neg tag] at hbound
      simp only [cost, if_neg tag, Nat.max_eq_right hbound.1]
      exact paid_by_future hbound.1 hbound.2
end WitegRefinedPrices
end

section
namespace WitegAllocatedMass
open WitegRefinedPrices WitegTagCancellation WitegSixSlabFloor
theorem residual_abundance (stripped : Nat → Nat) {tags pending : List Nat} {L Z w z : Nat}
    {permit : Nat → Bool} (hL : 2 ≤ L) (evenL : L % 2 = 0) (hw : 2 ≤ w)
    (poolDistinct : (tags ++ pending).Nodup)
    (sizes : ∀ q ∈ tags ++ pending, 2 ≤ q)
    (prime : ∀ q ∈ tags ++ pending, ∀ d, d ∣ q → d = 1 ∨ d = q)
    (ledger : (pending.map stripped).prod ∣ tags.prod * pending.prod)
    (ground : ∀ p ∈ pending, L ≤ p ∧ permit p = true ∧
      ∃ k i j : Nat, 0 < k ∧ (w^i * (z^j * stripped p)) % 2 = 1 ∧
        p+1 = 2^k * (w^i * (z^j * stripped p)) ∧ (0 < j → min L Z ≤ z)) :
    product (fun p => ratio (max 2 p)) pending ≤
      product (cost tags fun q => max (max L (2*q-1)) (tagFloor L Z w tags permit q)) tags *
      product (fun p => if stripped p = 1 then cap (max 2 p) else 1) pending := by
  have positive (p : Nat) (hp : p ∈ pending) : 0 < stripped p := by
    obtain ⟨_,_,k,i,j,_,_,form,_⟩ := ground p hp
    by_cases zero : stripped p = 0
    · simp [zero] at form
    · omega
  obtain ⟨assign,unused,allocated,ends,edge⟩ := WitegLeastDonor.capacity_allocation stripped
    hL evenL hw poolDistinct positive sizes prime ledger ground
  have disjoint (p : Nat) (hp : p ∈ pending) (ht : p ∈ tags) : False :=
    (List.nodup_append.mp poolDistinct).2.2 p ht p hp rfl
  have estimate := donor_floor_bound pending tags unused assign
    (fun q => max (max L (2*q-1)) (tagFloor L Z w tags permit q)) disjoint
    (fun p hp => sizes p (List.mem_append_right _ hp)) allocated edge
  have prices (p : Nat) (hp : p ∈ pending) :
      endpointPrice assign p = if stripped p = 1 then cap (max 2 p) else 1 := by
    cases h : assign p with
    | none => simp only [endpointPrice, h, if_pos ((ends p hp).mp h)]
    | some q =>
      have ne : stripped p ≠ 1 := by
        intro one
        have absent := (ends p hp).mpr one
        rw [h] at absent
        contradiction
      simp only [endpointPrice,h,if_neg ne]
  have congr (ps : List Nat) (sub : ∀ p ∈ ps, p ∈ pending) :
      product (endpointPrice assign) ps =
      product (fun p => if stripped p = 1 then cap (max 2 p) else 1) ps := by
    induction ps with
    | nil => rfl
    | cons p ps ih =>
      simp only [product, prices p (sub p (by simp)), ih (fun q hq => sub q (List.mem_cons_of_mem _ hq))]
  rw [congr pending (fun _ h => h)] at estimate
  exact estimate
end WitegAllocatedMass
end

section
namespace WitegRecordedMass
open WitegRefinedPrices WitegTagCancellation WitegSixSlabFloor
end WitegRecordedMass
end

section
namespace WitegBalance
open WitegForest
structure Balanced (r : Fraction) (pending : List Nat) (m d a b : Nat) : Prop where
  denominator : 0 < d
  targetDenominator : 0 < b
  positive : ∀ p ∈ pending, 0 < p
  ratio : Fraction.Represents r (a*d*pending.prod) (b*m*(pending.map Nat.succ).prod)
abbrev donorFactor (p : Nat) : Fraction := ⟨p+1,p⟩
private theorem prod_perm {xs ys : List Nat} (h : xs.Perm ys) : xs.prod = ys.prod := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp only [List.prod_cons, ih]
  | swap x y xs => simp only [List.prod_cons]; ac_rfl
  | trans _ _ ih jh => exact ih.trans jh
private theorem successors_pos (ps : List Nat) : 0 < (ps.map Nat.succ).prod := by
  induction ps with
  | nil => decide
  | cons p ps ih => exact Nat.mul_pos (Nat.succ_pos _) ih
theorem cross {r : Fraction} {pending : List Nat} {m d a b : Nat}
    (h : Balanced r pending m d a b) :
    r.num * (pending.map Nat.succ).prod * m * b = a * r.den * pending.prod * d := by
  calc
    _ = r.num * (b*m*(pending.map Nat.succ).prod) := by ac_rfl
    _ = (a*d*pending.prod)*r.den := h.ratio.cross
    _ = _ := by ac_rfl
theorem initial {pending : List Nat} {m d a b : Nat}
    (hm : 0 < m) (hd : 0 < d) (hb : 0 < b) (pos : ∀ p ∈ pending, 0 < p)
    (identity : (pending.map Nat.succ).prod * m * b = a * pending.prod * d) :
    Balanced Fraction.one pending m d a b := by
  refine ⟨hd, hb, pos, ⟨by decide, Nat.mul_pos (Nat.mul_pos hb hm) (successors_pos _), ?_⟩⟩
  change 1 * (b*m*(pending.map Nat.succ).prod) = (a*d*pending.prod)*1
  simpa only [Nat.one_mul,Nat.mul_one,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using identity
theorem selected_ratio (ps : List Nat) (pos : ∀ p ∈ ps, 0 < p) :
    Fraction.Represents (Fraction.product (ps.map donorFactor))
      (ps.map Nat.succ).prod ps.prod := by
  have ok (x : Fraction) (hx : x ∈ ps.map donorFactor) : 0 < x.den := by
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
    exact pos p hp
  have ratio := Fraction.product_rep (ps.map donorFactor) ok
  simpa only [List.map_map, Function.comp_def, donorFactor, List.map_id_fun', id_eq, Nat.succ_eq_add_one] using ratio
theorem advance {r : Fraction} {pending later : List Nat} {chosen actual : List (Nat × Nat)}
    {m d a b : Nat} (parent : Balanced r pending m d a b)
    (slab : pending.Perm (actual.map Prod.fst ++ later)) (choice : chosen.Perm actual) :
    Balanced (r.mul (Fraction.product ((chosen.map Prod.fst).map donorFactor))) later m d a b := by
  let ps := chosen.map Prod.fst
  have split : pending.Perm (ps ++ later) :=
    slab.trans ((choice.map Prod.fst).symm.append_right later)
  have dp : pending.prod = ps.prod * later.prod := by
    rw [prod_perm split, List.prod_append]
  have np : (pending.map Nat.succ).prod = (ps.map Nat.succ).prod * (later.map Nat.succ).prod := by
    rw [prod_perm (split.map Nat.succ), List.map_append, List.prod_append]
  have earlier (p : Nat) (hp : p ∈ ps) : 0 < p :=
    parent.positive p (split.mem_iff.mpr (List.mem_append_left _ hp))
  have later_pos (p : Nat) (hp : p ∈ later) : 0 < p :=
    parent.positive p (split.mem_iff.mpr (List.mem_append_right _ hp))
  have bm : 0 < b*m := by
    by_cases h : b*m = 0
    · have hp := parent.ratio.denom_pos
      rw [h, Nat.zero_mul] at hp
      exact (Nat.lt_irrefl _ hp).elim
    · exact Nat.pos_of_ne_zero h
  refine ⟨parent.denominator, parent.targetDenominator, later_pos, ?_⟩
  apply Fraction.transfer (Fraction.mul_rep parent.ratio (selected_ratio ps earlier))
    (Nat.mul_pos bm (successors_pos later))
  rw [dp,np]
  ac_rfl
end WitegBalance
end

section
namespace WitegPruneArithmetic
structure Ratio where
  num : Nat
  den : Nat
namespace Ratio
def one : Ratio := ⟨1,1⟩
def mul (a b : Ratio) : Ratio := ⟨a.num*b.num,a.den*b.den⟩
def add (a b : Ratio) : Ratio := ⟨a.num*b.den + b.num*a.den,a.den*b.den⟩
def sub (a b : Ratio) : Ratio := ⟨a.num*b.den - b.num*a.den,a.den*b.den⟩
def lt (a b : Ratio) : Bool := a.num*b.den < b.num*a.den
def pos (a : Ratio) : Bool := a.num > 0 && a.den > 0
end Ratio
def target : Ratio := ⟨4196191,4194304⟩
def factor (p : Nat) : Ratio := ⟨p+1,p⟩
def ceiling (p : Nat) : Ratio := ⟨p+1,p-1⟩
structure Header where
  w : Nat
  zExp : Nat
  residue : Bool
  terminals : List Nat
  baseTail : Ratio
structure Observation where
  rawExponent : Nat
  ratio : Ratio
  upperLeaf : Bool
structure Block where
  floors : List (Nat × Nat)
  rows : List Observation
structure Level where
  exponent : Nat
  price : Ratio
  blocks : List Block
end WitegPruneArithmetic
end

section
namespace WitegPruneArithmetic
end WitegPruneArithmetic
end

section
namespace WitegRecordedBlock
open WitegForest WitegTagCancellation WitegRefinedPrices WitegRecordedMass
def endpoints (stripped : Nat → Nat) (pending : List Nat) : Rat :=
  product (fun p => if stripped p=1 then cap (max 2 p) else 1) pending
theorem nonnegative (n d : Nat) : 0 ≤ mkRat n d := by
  by_cases zero : d=0
  · rw [zero,Rat.mkRat_zero]
  · have pos : (0 : Rat) < (d : Rat) := Rat.natCast_pos.mpr (Nat.pos_of_ne_zero zero)
    rw [Rat.mkRat_eq_div]
    apply Rat.le_of_mul_le_mul_right (c:=(d:Rat)) _ pos
    rw [Rat.zero_mul,Rat.div_mul_cancel (Rat.ne_of_gt pos)]
    exact Rat.natCast_nonneg
private theorem donor_product (ps : List Nat) (sizes : ∀ p ∈ ps, 2 ≤ p) :
    product (fun p => ratio (max 2 p)) ps = mkRat (ps.map Nat.succ).prod ps.prod := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    have eq : ratio (max 2 p) = mkRat (p+1 : Nat) p := by
      rw [Nat.max_eq_right (sizes p (by simp)),ratio,Rat.mkRat_eq_div]; rfl
    simp only [product,List.map_cons,List.prod_cons,eq,ih (fun q h => sizes q (List.mem_cons_of_mem _ h)),
      Rat.mkRat_mul_mkRat,Int.natCast_mul]
theorem exact_balance {r : Fraction} {pending : List Nat} {m d a b : Nat}
    (balance : WitegBalance.Balanced r pending m d a b) (sizes : ∀ p ∈ pending, 2 ≤ p) :
    Fraction.value r * product (fun p => ratio (max 2 p)) pending * mkRat m d = mkRat a b := by
  rw [donor_product pending sizes]
  simp only [Fraction.value,Rat.mkRat_mul_mkRat]
  have dp := List.prod_pos_iff_forall_pos_nat.mpr balance.positive
  apply (Rat.mkRat_eq_iff (Nat.ne_of_gt (Nat.mul_pos (Nat.mul_pos balance.ratio.stored_pos dp)
    balance.denominator)) (Nat.ne_of_gt balance.targetDenominator)).mpr
  have eq := WitegBalance.cross balance
  simpa only [Int.natCast_mul, Int.mul_assoc] using congrArg (fun n : Nat => (n:Int)) eq
end WitegRecordedBlock
end

section
namespace WitegTerminalColumns
open WitegForest WitegTerminalDyadicBound
private theorem nonneg (f : Fraction) : 0 ≤ Fraction.value f := by
  exact WitegRecordedBlock.nonnegative ..
def prodBy {α : Type} (f : α → Rat) : List α → Rat
  | [] => 1
  | x::xs => f x * prodBy f xs
private theorem mapped {α β : Type} (f : β → Rat) (g : α → β) (xs : List α) :
    prodBy f (xs.map g) = prodBy (fun x => f (g x)) xs := by
  induction xs with | nil => rfl | cons x xs ih => simp only [List.map_cons,prodBy,ih]
private theorem appendProd {α : Type} (f : α → Rat) (xs ys : List α) :
    prodBy f (xs++ys) = prodBy f xs * prodBy f ys := by
  induction xs with
  | nil => exact (Rat.one_mul _).symm
  | cons x xs ih => simp only [List.cons_append,prodBy,ih,Rat.mul_assoc]
private theorem flatProd {α β : Type} (f : β → Rat) (g : α → List β) (xs : List α) :
    prodBy f (xs.flatMap g) = prodBy (fun x => prodBy f (g x)) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.flatMap_cons,prodBy,appendProd,ih]
private theorem splitProd {α : Type} (f g : α → Rat) (xs : List α) :
    prodBy (fun x => f x * g x) xs = prodBy f xs * prodBy g xs := by
  induction xs with
  | nil => exact (Rat.one_mul _).symm
  | cons x xs ih =>
    simp only [prodBy,ih,Rat.mul_assoc]
    rw [←Rat.mul_assoc (g x), Rat.mul_comm (g x) (prodBy f xs), Rat.mul_assoc]
private theorem ones {α : Type} (xs : List α) : prodBy (fun _ => 1) xs = 1 := by
  induction xs with | nil => rfl | cons x xs ih => simp [prodBy,ih]
theorem transpose {α β : Type} (f : α → β → Rat) (xs : List α) (ys : List β) :
    prodBy (fun x => prodBy (f x) ys) xs = prodBy (fun y => prodBy (fun x => f x y) xs) ys := by
  induction xs with
  | nil => exact (ones ys).symm
  | cons x xs ih => simp only [prodBy,ih,splitProd]
def selected (keep : Nat → Bool) (x : Nat) : Rat :=
  if keep x then Fraction.value (cost x) else 1
private theorem exact_eq (keep : Nat → Bool) (n x : Nat) :
    tailProduct keep n x = prodBy (fun j => selected keep (2^j*x)) (List.range n) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ_eq_map, prodBy, mapped,tailProduct,ih]
    have shift (j : Nat) : 2^(j+1)*x = 2^j*(2*x) := by rw [Nat.pow_succ, Nat.mul_assoc]
    simp only [Nat.pow_zero,Nat.one_mul,shift,selected]
    split <;> simp only [Rat.one_mul]
def shortColumn (keep : Nat → Bool) (cut : Nat) : Nat → Nat → Rat
  | 0, _ => 1
  | n+1, x =>
    if cut ≤ x then Fraction.value (bound x)
    else selected keep x * shortColumn keep cut n (2*x)
theorem column_le (keep : Nat → Bool) (cut : Nat) (hc : 4 < cut) (n x : Nat) :
    tailProduct keep n x ≤ shortColumn keep cut n x := by
  induction n generalizing x with
  | zero => exact Rat.le_refl
  | succ n ih =>
    unfold shortColumn
    split
    · exact tailProduct_le _ _ _ (by omega)
    · unfold tailProduct selected
      split
      · exact Rat.mul_le_mul_of_nonneg_left (ih (2*x)) (nonneg _)
      · simp only [Rat.one_mul]; exact ih (2*x)
private theorem ratProd_map (xs : List Nat) :
    Fraction.ratProduct (xs.map ceiling) = prodBy (fun p => Fraction.value (ceiling p)) xs := by
  induction xs with | nil => rfl | cons x xs ih => simp only [List.map_cons,Fraction.ratProduct,prodBy,ih]
private theorem filterProd {α : Type} (f : α → Rat) (k : α → Bool) (xs : List α) :
    prodBy f (xs.filter k) = prodBy (fun x => if k x then f x else 1) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.filter_cons]; split <;> simp_all [prodBy]
private theorem maybes {α β : Type} (f : β → Rat) (g : α → Option β) (xs : List α) :
    prodBy f (xs.filterMap g) = prodBy (fun x => (g x).elim 1 f) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.filterMap_cons,prodBy]; cases g x <;> simp [prodBy,ih]
private theorem positives {α : Type} (f : α → Rat) (xs : List α)
    (h : ∀ x ∈ xs, 0 ≤ f x) : 0 ≤ prodBy f xs := by
  induction xs with
  | nil => exact (by decide : (0:Rat) ≤ 1)
  | cons x xs ih => exact Rat.mul_nonneg (h x (by simp)) (ih (fun y hy => h y (List.mem_cons_of_mem _ hy)))
private theorem monotone {α : Type} (f g : α → Rat) (xs : List α)
    (h : ∀ x ∈ xs, f x ≤ g x) (pos : ∀ x ∈ xs, 0 ≤ f x) : prodBy f xs ≤ prodBy g xs := by
  induction xs with
  | nil => exact Rat.le_refl
  | cons x xs ih =>
    have rest := ih (fun y hy => h y (List.mem_cons_of_mem _ hy)) (fun y hy => pos y (List.mem_cons_of_mem _ hy))
    apply Rat.le_trans (Rat.mul_le_mul_of_nonneg_right (h x (by simp))
      (positives f xs (fun y hy => pos y (List.mem_cons_of_mem _ hy))))
    exact Rat.mul_le_mul_of_nonneg_left rest (Rat.le_trans (pos x (by simp)) (h x (by simp)))
def keep (P : Nat → Bool) (L x : Nat) : Bool := P (x-1) && decide (L ≤ x-1)
def pool (P : Nat → Bool) (k : Nat) (ws : List Nat) :=
  (List.range k).flatMap fun j => ws.filterMap fun wi =>
    let p := 2^(j+1)*wi-1
    if P p then some p else none
theorem pool_bound (P : Nat → Bool) (k L cut : Nat) (hc : 4 < cut) (ws : List Nat)
    (hw : ∀ v ∈ ws, 0 < v) :
    Fraction.ratProduct (((pool P k ws).filter (fun p => decide (L ≤ p))).map ceiling) ≤
      prodBy (fun wi => shortColumn (keep P L) cut k (2*wi)) ws := by
  rw [ratProd_map,filterProd,pool,flatProd]
  simp only [maybes]
  have rewriteRow (j : Nat) : prodBy (fun wi =>
      (if P (2^(j+1)*wi-1) then some (2^(j+1)*wi-1) else none).elim 1
        (fun p => if decide (L ≤ p) then Fraction.value (ceiling p) else 1)) ws =
      prodBy (fun wi => selected (keep P L) (2^j*(2*wi))) ws := by
    induction ws with
    | nil => rfl
    | cons wi rest ih =>
      simp only [prodBy,ih (fun v hv => hw v (List.mem_cons_of_mem _ hv))]
      have hwi := hw wi (by simp)
      have hp : 0 < 2^(j+1)*wi := Nat.mul_pos (Nat.pow_pos (by decide)) hwi
      rw [← Nat.mul_assoc,← Nat.pow_succ]
      have unit : ceiling (2^(j+1)*wi-1) = cost (2^(j+1)*wi) := by
        unfold ceiling cost
        congr 1; omega
      simp only [selected,keep]
      split <;> simp_all
  simp only [rewriteRow]
  rw [transpose]
  simp only [← exact_eq]
  apply monotone _ _ _ (fun wi _ => column_le _ cut hc _ _)
  intro wi _
  rw [exact_eq]
  apply positives
  intro j _
  unfold selected
  split
  · exact nonneg _
  · decide
def price (w e L cut : Nat) (mode : Mode) : Rat :=
  let z := 2^e
  let k := max 100 (z.log2+13)
  let i := max 5 ((z.log2+13)/w.log2)
  Fraction.value (makeConfig w e mode).tailCap *
    prodBy (fun wi => shortColumn (keep (WitegDonorFilter.permitted w) L) cut k (2*wi))
      ((List.range (i+1)).map (w^·))
theorem price_bound (w e L cut : Nat) (mode : Mode) (hw : 0 < w) (hL : 2 ≤ L) (hc : 4 < cut)
    (hp : 0 < (makeConfig w e mode).tailCap.den) :
    Fraction.value (terminalCap (makeConfig w e mode) L) ≤ price w e L cut mode := by
  rw [(terminalCap_value _ hL hp).2]
  unfold price
  apply Rat.mul_le_mul_of_nonneg_left _ (nonneg _)
  apply pool_bound _ _ _ _ hc
  intro wi hwi
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hwi
  exact Nat.pow_pos hw
end WitegTerminalColumns
end

section
namespace WitegRejectedDispatch
open WitegForest
def nextStates (s : State) (L : Nat) (ps : List Pair) : List (Option State) :=
  let pool := s.tags.prod
  let choices := WitegFiniteAbundance.admissibleChoices pool ps
  choices.map fun chosen =>
    let left := pool / (chosen.map Prod.snd).prod
    let (remainder, keep) := consume s.tags left
    let donors := chosen.map Prod.fst
    if remainder != 1 then none else
      some ⟨2*L, (donors++keep).mergeSort, s.ratio.mul (Fraction.product (donors.map factor))⟩
def jumpOf (s : State) : Nat :=
  WitegSlabJump.jump s.lower (s.ratio.num*target.den) (s.ratio.den*target.num)
theorem lower_decision (c : Config) (s : State) (h : s.ratio.lt target = false) :
    dispatch c s = .lower := by simp [dispatch,h]
theorem upper_decision (c : Config) (s : State) (L : Nat) (t a : Fraction)
    (hlo : s.ratio.lt target = true) (hj : jumpOf s = L)
    (ht : terminalCap c L = t) (ha : capacity c L s.tags = a)
    (hhi : (Fraction.product [s.ratio,c.base,t,a]).lt target = true) :
    dispatch c s = .upper := by
  simp only [dispatch,hlo,Bool.not_true,Bool.false_eq_true,if_false]
  change (if (Fraction.product [s.ratio,c.base,terminalCap c (jumpOf s),
    capacity c (jumpOf s) s.tags]).lt target then _ else _) = _
  rw [hj,ht,ha,hhi]
  rfl
theorem children_decision (c : Config) (s : State) (L : Nat) (t a : Fraction) (ps : List Pair)
    (hlo : s.ratio.lt target = true) (hj : jumpOf s = L)
    (ht : terminalCap c L = t) (ha : capacity c L s.tags = a)
    (hhi : (Fraction.product [s.ratio,c.base,t,a]).lt target = false)
    (hcut : (if c.residue then decide (2*L > 4*c.Z - 1) else decide (L ≥ c.Z)) = false)
    (hc : candidates c L s.tags = ps) :
    dispatch c s = .children (nextStates s L ps) := by
  simp only [dispatch,hlo,Bool.not_true,Bool.false_eq_true,if_false]
  unfold jumpOf at hj
  rw [hj,ht,ha,hhi]
  simp only [Bool.false_eq_true,if_false]
  have hcut' : ¬ (if c.residue then 2*L > 4*c.Z-1 else L ≥ c.Z) := by
    split <;> rename_i h <;> simp_all
  rw [if_neg hcut',hc]
  rfl
theorem visit_lower (c : Config) (s : State) (d : Nat) (h : dispatch c s = .lower) :
    (visit c (d+1) s).unresolved = 0 := by
  change (WitegTreeTraversal.visit (dispatch c) (d+1) s).unresolved = 0
  rw [WitegTreeTraversal.visit,h]
theorem visit_upper (c : Config) (s : State) (d : Nat) (h : dispatch c s = .upper) :
    (visit c (d+1) s).unresolved = 0 := by
  change (WitegTreeTraversal.visit (dispatch c) (d+1) s).unresolved = 0
  rw [WitegTreeTraversal.visit,h]
theorem visit_children (c : Config) (s : State) (d : Nat) (xs : List (Option State))
    (h : dispatch c s = .children xs)
    (hx : (WitegTreeTraversal.childrenCount (visit c d) xs).unresolved = 0) :
    (visit c (d+1) s).unresolved = 0 := by
  change (WitegTreeTraversal.visit (dispatch c) (d+1) s).unresolved = 0
  rw [WitegTreeTraversal.visit,h]
  exact Nat.zero_add _ |>.trans hx
theorem cons_closed (f : State → Count) (s : State) (xs : List (Option State))
    (h : (f s).unresolved = 0) (ht : (WitegTreeTraversal.childrenCount f xs).unresolved = 0) :
    (WitegTreeTraversal.childrenCount f (.some s :: xs)).unresolved = 0 := by
  change (f s).unresolved + (WitegTreeTraversal.childrenCount f xs).unresolved = 0
  rw [h,ht]
end WitegRejectedDispatch
end

section
namespace WitegRejectedDispatch
open WitegForest
def insertTag (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: insertTag x ys
def checkedSort (xs : List Nat) : List Nat :=
  let ys := xs.foldr insertTag []
  if xs.Perm ys ∧ ys.Pairwise (· ≤ ·) then ys else xs.mergeSort
theorem checkedSort_eq (xs : List Nat) : checkedSort xs = xs.mergeSort := by
  simp only [checkedSort]
  split
  next h =>
    apply List.Perm.eq_of_pairwise (le := (· ≤ ·))
    · intro a b _ _ ab ba
      exact Nat.le_antisymm ab ba
    · exact h.2
    · simpa using (List.pairwise_mergeSort (le := fun a b : Nat => decide (a ≤ b))
        (by intro a b c ab bc; simpa using Nat.le_trans (of_decide_eq_true ab) (of_decide_eq_true bc))
        (by intro a b; simp [Nat.le_total]) xs)
    · exact h.1.symm.trans (List.mergeSort_perm xs _).symm
  next => rfl
def checkedNext (s : State) (L : Nat) (ps : List Pair) : List (Option State) :=
  let pool := s.tags.prod
  let choices := WitegFiniteAbundance.admissibleChoices pool ps
  choices.map fun chosen =>
    let left := pool / (chosen.map Prod.snd).prod
    let (remainder, keep) := consume s.tags left
    let donors := chosen.map Prod.fst
    if remainder != 1 then none else
      some ⟨2*L, checkedSort (donors++keep), s.ratio.mul (Fraction.product (donors.map factor))⟩
theorem next_checked (s : State) (L : Nat) (ps : List Pair) :
    nextStates s L ps = checkedNext s L ps := by simp only [nextStates,checkedNext,checkedSort_eq]
theorem search_closed {w e : Nat} {m : Mode} {c : Config}
    (hc : makeConfig w e m = c) (hv : c.valid = true)
    (closed : (visit c (e+2) ⟨2048,[31,223,607],Fraction.one⟩).unresolved = 0) :
    (searchMode w e m).unresolved = 0 := by
  simpa only [searchMode,hc,hv,if_true] using closed
end WitegRejectedDispatch
end

section
namespace WitegRejectedDispatch
open WitegForest
theorem expand_or_prune (c : Config) (s : State) (d L : Nat) (ps : List Pair)
    (hj : jumpOf s = L)
    (hcut : (if c.residue then decide (2*L > 4*c.Z - 1) else decide (L ≥ c.Z)) = false)
    (hp : candidates c L s.tags = ps)
    (hc : (WitegTreeTraversal.childrenCount (visit c d) (checkedNext s L ps)).unresolved = 0) :
    (visit c (d+1) s).unresolved = 0 := by
  cases hlo : s.ratio.lt target with
  | false => exact visit_lower c s d (lower_decision c s hlo)
  | true =>
    cases hhi : (Fraction.product [s.ratio,c.base,terminalCap c L,capacity c L s.tags]).lt target with
    | true => exact visit_upper c s d (upper_decision c s L _ _ hlo hj rfl rfl hhi)
    | false =>
      have actual := children_decision c s L _ _ ps hlo hj rfl rfl hhi hcut hp
      rw [next_checked] at actual
      exact visit_children c s d _ actual hc
theorem prune_either (c : Config) (s : State) (d L : Nat) (t a : Fraction)
    (hj : jumpOf s = L) (ht : terminalCap c L = t) (ha : capacity c L s.tags = a)
    (hu : (Fraction.product [s.ratio,c.base,t,a]).lt target = true) :
    (visit c (d+1) s).unresolved = 0 := by
  cases hlo : s.ratio.lt target with
  | false => exact visit_lower c s d (lower_decision c s hlo)
  | true => exact visit_upper c s d (upper_decision c s L t a hlo hj ht ha hu)
end WitegRejectedDispatch
end

section
namespace WitegRejectedHorizon
open WitegForest
def slabList (c : Config) (L : Nat) (tags js : List Nat) : List Pair :=
  js.flatMap fun j => candidates c (L*2^j) tags
def charges (tags : List Nat) (xs : List Pair) : List Pair :=
  xs.filterMap fun (p,d) => if 1 < d then some (p,leastTag d tags) else none
def updateFloor (q a : Nat) (v : Pair) := if q == v.2 then min a v.1 else a
def floorFrom (q base : Nat) (xs : List Pair) : Nat := xs.foldl (updateFloor q) base
theorem floorFrom_le_base (q base : Nat) (xs : List Pair) : floorFrom q base xs ≤ base := by
  induction xs generalizing base with
  | nil => exact Nat.le_refl _
  | cons hd tl ih =>
    apply Nat.le_trans (ih (updateFloor q base hd))
    unfold updateFloor
    split
    · exact Nat.min_le_left ..
    · exact Nat.le_refl _
theorem floorFrom_mono (q : Nat) (xs : List Pair) {a b : Nat} (h : a ≤ b) :
    floorFrom q a xs ≤ floorFrom q b xs := by
  induction xs generalizing a b with
  | nil => exact h
  | cons hd tl ih =>
    apply ih (a := updateFloor q a hd) (b := updateFloor q b hd)
    unfold updateFloor
    split
    · exact Nat.le_min.mpr ⟨Nat.le_trans (Nat.min_le_left ..) h, Nat.min_le_right ..⟩
    · exact h
theorem floorFrom_ge (q : Nat) (xs : List Pair) {stop base : Nat}
    (baseOK : stop ≤ base) (large : ∀ p ∈ xs, stop ≤ p.1) : stop ≤ floorFrom q base xs := by
  induction xs generalizing base with
  | nil => exact baseOK
  | cons hd tl ih =>
    apply ih (base := updateFloor q base hd) _ (fun t ht => large t (List.mem_cons_of_mem _ ht))
    unfold updateFloor
    split
    · exact Nat.le_min.mpr ⟨baseOK,large hd (by simp)⟩
    · exact baseOK
theorem cutoff_le_full (q D stop : Nat) (before later : List Pair)
    (far : ∀ p ∈ later, stop ≤ p.1) :
    floorFrom q (min stop D) before ≤ floorFrom q D (before ++ later) := by
  let f := floorFrom q (min stop D) before
  have fs : f ≤ stop := Nat.le_trans (floorFrom_le_base ..) (Nat.min_le_left _ _)
  have fb : f ≤ floorFrom q D before := floorFrom_mono q before (Nat.min_le_right _ _)
  change f ≤ (before ++ later).foldl (updateFloor q) D
  rw [List.foldl_append]
  exact floorFrom_ge q later fb (fun p hp => Nat.le_trans fs (far p hp))
theorem candidate_lower {c : Config} {L : Nat} {tags : List Nat} {p : Pair}
    (h : p ∈ candidates c L tags) : L ≤ p.1 := by
  obtain ⟨d,_,hd⟩ := List.mem_flatMap.mp h
  obtain ⟨i,_,hi⟩ := List.mem_filterMap.mp hd
  dsimp only at hi
  split at hi
  next cond =>
    obtain rfl := Option.some.inj hi
    exact cond.2.1
  next => contradiction
theorem charged_lower {xs : List Pair} (tags : List Nat) {stop : Nat}
    (allLarge : ∀ p ∈ xs, stop ≤ p.1) : ∀ p ∈ charges tags xs, stop ≤ p.1 := by
  intro p hp
  obtain ⟨⟨n,d⟩,h,eq⟩ := List.mem_filterMap.mp hp
  dsimp only at eq
  split at eq
  next =>
    obtain rfl := Option.some.inj eq
    exact allLarge (n,d) h
  next => contradiction
def defaultFloor (c : Config) (L q : Nat) : Nat := min (64*L) (2*q*min L c.Z - 1)
def shortFloor (c : Config) (L : Nat) (tags : List Nat) (q k : Nat) : Nat :=
  floorFrom q (min (L*2^k) (defaultFloor c L q))
    (charges tags (slabList c L tags ((List.range 6).take k)))
def fullFloor (c : Config) (L : Nat) (tags : List Nat) (q : Nat) : Nat :=
  floorFrom q (defaultFloor c L q) (charges tags (slabList c L tags (List.range 6)))
theorem shortFloor_le_full (c : Config) (L : Nat) (tags : List Nat) (q k : Nat) :
    shortFloor c L tags q k ≤ fullFloor c L tags q := by
  let f := fun j => candidates c (L*2^j) tags
  let lo := charges tags (((List.range 6).take k).flatMap f)
  let hi := charges tags (((List.range 6).drop k).flatMap f)
  have hc : lo ++ hi = charges tags (slabList c L tags (List.range 6)) := by
    unfold lo hi charges slabList
    rw [← List.filterMap_append, ← List.flatMap_append, List.take_append_drop]
  unfold fullFloor
  rw [← hc]
  apply cutoff_le_full (before := lo) (later := hi)
  apply charged_lower
  intro p hp
  obtain ⟨j,hj,hm⟩ := List.mem_flatMap.mp hp
  rw [List.range_eq_range', List.drop_range'] at hj
  have ge : k ≤ j := by simpa using (List.mem_range'_1.mp hj).1
  exact Nat.le_trans (Nat.mul_le_mul_left L (Nat.pow_le_pow_right (by decide) ge)) (candidate_lower hm)
theorem capacity_full (c : Config) (L : Nat) (tags : List Nat) :
    capacity c L tags = Fraction.product
      (tags.map (fun q => ceiling (max L (max (2*q-1) (fullFloor c L tags q))))) := rfl
end WitegRejectedHorizon
end

section
namespace WitegRejectedHorizon
open WitegForest WitegRefinedPrices WitegRejectedDispatch
def chargesPrice (tags : List Nat) (f : Nat → Nat) : Fraction :=
  Fraction.product (tags.map fun q => ceiling (f q))
private theorem prices_positive {tags : List Nat} {f : Nat → Nat}
    (hf : ∀ q ∈ tags, 2 ≤ f q) : ∀ x ∈ tags.map (fun q => ceiling (f q)), 0 < x.den := by
  intro x hx
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hx
  have := hf q hq
  change 0 < f q - 1
  omega
private theorem mass_nonneg (xs : List Fraction) : 0 ≤ Fraction.ratProduct xs := by
  induction xs with
  | nil => decide
  | cons x xs ih => exact Rat.mul_nonneg (WitegRecordedBlock.nonnegative ..) ih
private theorem prices_mono (tags : List Nat) (f g : Nat → Nat)
    (hf : ∀ q ∈ tags, 2 ≤ f q) (fg : ∀ q ∈ tags, f q ≤ g q) :
    Fraction.value (chargesPrice tags g) ≤ Fraction.value (chargesPrice tags f) := by
  unfold chargesPrice
  rw [Fraction.value_product _ (prices_positive fun q h => Nat.le_trans (hf q h) (fg q h)),
      Fraction.value_product _ (prices_positive hf)]
  induction tags with
  | nil => exact Rat.le_refl
  | cons q qs ih =>
    change Fraction.value (ceiling (g q)) * _ ≤ Fraction.value (ceiling (f q)) * _
    have hcap : Fraction.value (ceiling (g q)) ≤ Fraction.value (ceiling (f q)) := by
      simpa only [Fraction.value_eq_div, ceiling, cap] using cap_antitone (hf q (by simp)) (fg q (by simp))
    have rest := ih (fun p hp => hf p (List.mem_cons_of_mem _ hp)) (fun p hp => fg p (List.mem_cons_of_mem _ hp))
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right hcap (mass_nonneg _))
      (Rat.mul_le_mul_of_nonneg_left rest (WitegRecordedBlock.nonnegative ..))
def horizonCap (c : Config) (L : Nat) (tags : List Nat) (k : Nat) : Fraction :=
  chargesPrice tags (fun q => max L (max (2*q-1) (shortFloor c L tags q k)))
theorem horizon_value (c : Config) {L : Nat} (hL : 2 ≤ L) (tags : List Nat) (k : Nat) :
    Fraction.value (capacity c L tags) ≤ Fraction.value (horizonCap c L tags k) := by
  rw [capacity_full]
  apply prices_mono
  · intro q _
    exact Nat.le_trans hL (Nat.le_max_left ..)
  · intro q _
    exact Nat.max_le.mpr ⟨Nat.le_max_left .., Nat.le_trans (Nat.max_le.mpr
      ⟨Nat.le_max_left .., Nat.le_trans (shortFloor_le_full c L tags q k) (Nat.le_max_right ..)⟩)
      (Nat.le_max_right ..)⟩
end WitegRejectedHorizon
end

section
namespace WitegTerminalTable
open WitegForest WitegTerminalColumns WitegTerminalDyadicBound WitegRejectedHorizon WitegRejectedDispatch
structure Column where
  small : List Nat
  major : Rat
def prepare (P : Nat → Bool) (cut : Nat) : Nat → Nat → Column
  | 0, _ => ⟨[],1⟩
  | n+1, x =>
    if cut ≤ x then ⟨[],Fraction.value (bound x)⟩ else
    let next := prepare P cut n (2*x)
    if P (x-1) then ⟨x::next.small,next.major⟩ else next
def eval (L : Nat) (c : Column) : Rat :=
  prodBy (fun x => if L ≤ x-1 then Fraction.value (cost x) else 1) c.small * c.major
theorem eval_eq (P : Nat → Bool) (cut n x L : Nat) :
    eval L (prepare P cut n x) = shortColumn (keep P L) cut n x := by
  induction n generalizing x with
  | zero => simp only [prepare,eval,prodBy,shortColumn,Rat.one_mul]
  | succ n ih =>
    rw [prepare,shortColumn]
    split
    · simp only [eval,prodBy,Rat.one_mul]
    · split
      · rename_i hp
        rw [selected,keep,hp]
        simp only [Bool.true_and,decide_eq_true_eq,eval,prodBy, Rat.mul_assoc]
        rw [← ih,eval]
      · rename_i hp
        have hFalse : P (x-1) = false := Bool.eq_false_iff.mpr hp
        rw [selected,keep,hFalse]
        simp only [Bool.false_and,Bool.false_eq_true,if_false,Rat.one_mul]
        exact ih _
def prepareRow (w e cut : Nat) : List Column :=
  let z := 2^e
  let k := max 100 (z.log2+13)
  let i := max 5 ((z.log2+13)/w.log2)
  ((List.range (i+1)).map (w^·)).map fun wi => prepare (WitegDonorFilter.permitted w) cut k (2*wi)
def tablePrice (tail : Fraction) (cols : List Column) (L : Nat) : Rat :=
  Fraction.value tail * prodBy (eval L) cols
private theorem mapped {α β : Type} (f : β → Rat) (g : α → β) (xs : List α) :
    prodBy f (xs.map g) = prodBy (fun x => f (g x)) xs := by
  induction xs with | nil => rfl | cons x xs ih => simp only [List.map_cons,prodBy,ih]
theorem table_eq (w e cut L : Nat) (mode : Mode) :
    tablePrice (makeConfig w e mode).tailCap (prepareRow w e cut) L = price w e L cut mode := by
  simp only [prepareRow,tablePrice,price,mapped,eval_eq]
theorem table_bound (w e L cut : Nat) (mode : Mode) (hw : 0 < w) (hL : 2 ≤ L) (hc : 4 < cut)
    (hp : 0 < (makeConfig w e mode).tailCap.den) :
    Fraction.value (terminalCap (makeConfig w e mode) L) ≤
      tablePrice (makeConfig w e mode).tailCap (prepareRow w e cut) L := by
  rw [table_eq]
  exact price_bound _ _ _ _ _ hw hL hc hp
theorem prune (c : Config) (s : State) (d L k : Nat) (t : Rat)
    (hj : jumpOf s = L) (hL : 2 ≤ L) (tp : 0 < c.tailCap.den)
    (up : Fraction.value (terminalCap c L) ≤ t)
    (hr : 0 < s.ratio.den) (hb : 0 < c.base.den)
    (below : Fraction.value s.ratio * (Fraction.value c.base *
      (t * Fraction.value (horizonCap c L s.tags k))) < Fraction.value target) :
    (visit c (d+1) s).unresolved = 0 := by
  apply prune_either c s d L _ _ hj rfl rfl
  have ht := (terminalCap_value c hL tp).1
  have ha : 0 < (capacity c L s.tags).den := by
    rw [capacity_full]
    apply (Fraction.product_rep _ _).stored_pos
    intro x hx
    obtain ⟨q,_,rfl⟩ := List.mem_map.mp hx
    change 0 < max L (max _ _) - 1
    omega
  have allPos : ∀ x ∈ [s.ratio,c.base,terminalCap c L,capacity c L s.tags], 0 < x.den := by
    simp [hr,hb,ht,ha]
  apply (Fraction.value_lt (Fraction.product_rep _ allPos).stored_pos (by decide)).mpr
  rw [Fraction.value_product _ allPos]
  simp only [Fraction.ratProduct,Rat.mul_one]
  apply Rat.not_le.mp
  intro back
  apply Rat.not_le.mpr below
  apply Rat.le_trans back
  apply Rat.mul_le_mul_of_nonneg_left _ (WitegRecordedBlock.nonnegative ..)
  apply Rat.mul_le_mul_of_nonneg_left _ (WitegRecordedBlock.nonnegative ..)
  apply Rat.le_trans (Rat.mul_le_mul_of_nonneg_right up (WitegRecordedBlock.nonnegative ..))
  exact Rat.mul_le_mul_of_nonneg_left (horizon_value _ hL _ _) (Rat.le_trans (WitegRecordedBlock.nonnegative ..) up)
end WitegTerminalTable
end

section
namespace WitegFastLookup
open WitegFiniteAbundance
def trial (L d v : Nat) (permit : Nat → Bool) : Option (Nat × Nat) :=
  let p := 2 ^ slabExponent L v * v - 1
  if v < L ∧ L ≤ p ∧ p < 2*L ∧ permit p then some (p,d) else none
def scan (L w d : Nat) (permit : Nat → Bool) : Nat → Nat → List (Nat × Nat)
  | 0, _ => []
  | fuel+1, v =>
    if L ≤ v ∧ 0 < w then [] else
      let rest := scan L w d permit fuel (v*w)
      match trial L d v permit with | none => rest | some hit => hit :: rest
def fast (L w : Nat) (tags : List Nat) (permit : Nat → Bool) : List (Nat × Nat) :=
  (tagProducts L tags).flatMap fun d => scan L w d permit (L.log2+1) d
end WitegFastLookup
end

section
namespace WitegFastLookup
open WitegFiniteAbundance
theorem scan_eq (L w d : Nat) (permit : Nat → Bool) (fuel i : Nat) :
    scan L w d permit fuel (w^i*d) = (List.range' i fuel).filterMap
      (fun j => trial L d (w^j*d) permit) := by
  induction fuel generalizing i with
  | zero => rfl
  | succ fuel ih =>
    rw [scan]
    split
    · rename_i skip
      symm
      apply List.filterMap_eq_nil_iff.mpr
      intro j hj
      have hi := (List.mem_range'_1.mp hj).1
      have hle := Nat.mul_le_mul_right d (Nat.pow_le_pow_right skip.2 hi)
      have large := Nat.le_trans skip.1 hle
      simp [trial, Nat.not_lt.mpr large]
    · rw [List.range'_succ, List.filterMap_cons]
      have next : w^i*d*w = w^(i+1)*d := by
        simp only [Nat.pow_succ, Nat.mul_left_comm, Nat.mul_comm]
      rw [next, ih]
      cases trial L d (w^i*d) permit <;> rfl
theorem slabCandidates_eq_fast : @slabCandidates = @fast := by
  funext L w tags permit
  unfold slabCandidates fast
  congr 1
  funext d
  simpa only [List.range_eq_range', Nat.pow_zero, Nat.one_mul, trial] using
    (scan_eq L w d permit (L.log2+1) 0).symm
end WitegFastLookup
end

section
section
namespace WitegStrictPools
open WitegForest WitegFastLookup WitegTreeTraversal WitegRejectedDispatch
def forceNat {α : Type} (n : Nat) (f : Nat → α) : α :=
  match n with | 0 => f 0 | k+1 => f (Nat.succ k)
theorem forceNat_eq {α : Type} (n : Nat) (f : Nat → α) : forceNat n f = f n := by
  cases n <;> rfl
def forceList {α : Type} : List Nat → (List Nat → α) → α
  | [], f => f []
  | a::as, f => forceNat a fun x => forceList as fun xs => f (x::xs)
theorem forceList_eq {α : Type} (l : List Nat) (f : List Nat → α) : forceList l f = f l := by
  induction l generalizing f with
  | nil => rfl
  | cons x xs ih => simp only [forceList, forceNat_eq, ih]
def forceFraction {α : Type} (r : Fraction) (f : Fraction → α) : α :=
  forceNat r.num fun n => forceNat r.den fun d => f ⟨n,d⟩
theorem forceFraction_eq {α : Type} (r : Fraction) (f : Fraction → α) :
    forceFraction r f = f r := by simp only [forceFraction, forceNat_eq]
def forceState {α : Type} (s : State) (f : State → α) : α :=
  forceNat s.lower fun L => forceFraction s.ratio fun r => forceList s.tags fun tags => f ⟨L,tags,r⟩
theorem forceState_eq {α : Type} (s : State) (f : State → α) :
    forceState s f = f s := by simp only [forceState, forceNat_eq, forceFraction_eq, forceList_eq]
def forcePairs {α : Type} : List Pair → (List Pair → α) → α
  | [], f => f []
  | (p,d)::ys, f => forceNat p fun n => forceNat d fun k => forcePairs ys fun tail => f ((n,k)::tail)
theorem forcePairs_eq {α : Type} (xs : List Pair) (f : List Pair → α) : forcePairs xs f = f xs := by
  induction xs generalizing f with
  | nil => rfl
  | cons x xs ih => cases x; simp only [forcePairs,forceNat_eq,ih]
end WitegStrictPools
namespace WitegRawProducts
open WitegForest
def scales (a b : Fraction) := ∃ k : Nat, 0 < k ∧ a.num = k*b.num ∧ a.den = k*b.den
theorem same (b : Fraction) : scales b b := ⟨1,by decide,by simp,by simp⟩
theorem chain {a b c : Fraction} : scales a b → scales b c → scales a c := by
  rintro ⟨k,hk,hn,hd⟩ ⟨l,hl,tn,td⟩
  exact ⟨k*l, Nat.mul_pos hk hl,by rw [hn,tn,Nat.mul_assoc],by rw [hd,td,Nat.mul_assoc]⟩
def raw (a b : Fraction) : Fraction := ⟨a.num*b.num,a.den*b.den⟩
theorem norm (n d : Nat) : scales ⟨n,d⟩ (Fraction.norm n d) := by
  by_cases hp : n.gcd d = 0
  · obtain ⟨rfl,rfl⟩ := Nat.gcd_eq_zero_iff.mp hp
    exact ⟨1,by decide,rfl,rfl⟩
  · exact ⟨n.gcd d,Nat.pos_of_ne_zero hp,(Nat.mul_div_cancel' (Nat.gcd_dvd_left n d)).symm,
      (Nat.mul_div_cancel' (Nat.gcd_dvd_right n d)).symm⟩
theorem mul {a b c d : Fraction} (u : scales a b) (v : scales c d) :
    scales (raw a c) (b.mul d) := by
  apply chain (b := raw b d) _ (norm (b.num*d.num) (b.den*d.den))
  obtain ⟨k,hk,hn,hd⟩ := u
  obtain ⟨l,hl,tn,td⟩ := v
  refine ⟨k*l,Nat.mul_pos hk hl,?_,?_⟩
  · simp only [raw,hn,tn]; ac_rfl
  · simp only [raw,hd,td]; ac_rfl
theorem foldRaw (xs : List Fraction) {a b : Fraction} (h : scales a b) :
    scales (xs.foldl raw a) (xs.foldl Fraction.mul b) := by
  induction xs generalizing a b with
  | nil => exact h
  | cons x xs ih => exact ih (mul h (same x))
end WitegRawProducts
namespace WitegGcdFree
open WitegForest WitegRawProducts WitegStrictPools WitegRejectedDispatch
end WitegGcdFree
namespace WitegSmallSieve
open WitegDonorFilter WitegForest WitegStrictPools WitegRejectedDispatch WitegRawProducts
private theorem reduced_square_mul (x b m : Nat) :
    ((x % m)^2 * b) % m = (x^2 * b) % m := by
  calc
    _ = (((x % m)^2) % m * (b % m)) % m := Nat.mul_mod _ _ _
    _ = ((x^2 % m) * (b % m)) % m := by rw [← Nat.pow_mod x 2 m]
    _ = _ := (Nat.mul_mod _ _ _).symm
theorem powStep_spec (fuel a m e : Nat) (enough : e < 2^fuel) :
    powStep a m fuel e = a^e % m := by
  induction fuel generalizing e with
  | zero =>
    have ez : e = 0 := by simpa using enough
    simp [ez, powStep]
  | succ fuel ih =>
    have half : e/2 < 2^fuel := (Nat.div_lt_iff_lt_mul (by decide)).2 (by simpa [Nat.pow_succ] using enough)
    have decomp : (a^(e/2))^2 * a^(e%2) = a^e := by
      rw [← Nat.pow_mul, ← Nat.pow_add]
      congr 1
      omega
    rw [powStep, ih _ half, reduced_square_mul, decomp]
theorem powMod_spec (a e m : Nat) : powMod a e m = a^e % m := by
  apply powStep_spec
  by_cases h : e = 0
  · simp [h]
  · exact (Nat.log2_lt h).mp (Nat.lt_succ_self _)
def sifted (w p : Nat) :=
  if [2,3,5,7,11].any (fun a => p%a == 0) then false else permitted w p
theorem sifted_eq (w p : Nat) : sifted w p = permitted w p := by
  unfold sifted
  split
  · rename_i h
    cases hp : permitted w p with
    | false => rfl
    | true =>
      obtain ⟨a,ha,hd⟩ := List.any_eq_true.mp h
      have dvd : a ∣ p := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hd)
      have large : 2100 ≤ p := by
        simp only [permitted,Bool.and_eq_true,decide_eq_true_eq] at hp
        exact hp.1.1.1
      have hpw : powMod a (p-1) p = 1 := by
        simp only [permitted,Bool.and_eq_true,List.all_eq_true,beq_iff_eq] at hp
        exact hp.2 a ha
      rw [powMod_spec] at hpw
      have splitExp : p-1 = (p-2)+1 := by omega
      have factor : a ∣ a^(p-1) := by
        rw [splitExp, Nat.pow_succ]
        exact Nat.dvd_mul_left _ _
      have divOne := (Nat.dvd_mod_iff dvd).2 factor
      rw [hpw,Nat.dvd_one] at divOne
      subst a
      simp at ha
  · rfl
end WitegSmallSieve
namespace WitegPrimitive
open WitegForest WitegStrictPools WitegRejectedDispatch WitegRawProducts
open WitegDonorFilter WitegFiniteAbundance WitegFastLookup
def expStep (a m fuel : Nat) : Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat) (fun _ => 1%m) (fun _ go e =>
    forceNat (go (e/2)) fun x => (x*x*a^(e%2))%m) fuel
theorem expStep_eq (a m fuel : Nat) : expStep a m fuel = powStep a m fuel := by
  induction fuel with
  | zero => rfl
  | succ n ih =>
    funext e
    change forceNat (expStep a m n (e/2)) (fun x => (x*x*a^(e%2))%m) = _
    rw [forceNat_eq,ih,powStep,Nat.pow_two]
def permit (w p : Nat) :=
  if [2,3,5,7,11].any (fun a => p%a == 0) then false else
    decide (2100 ≤ p ∧ p ≠ w) &&
    [3,5,7,19].all (fun q => (p+1)%q != 0) &&
    [2,3,5,7,11].all (fun a => expStep a p ((p-1).log2+1) (p-1) == 1)
theorem permit_eq (w : Nat) : permit w = permitted w := by
  funext p
  rw [← WitegSmallSieve.sifted_eq w p]
  simp only [permit,WitegSmallSieve.sifted,permitted,powMod,expStep_eq]
def walk (L w d : Nat) (P : Nat → Bool) (fuel : Nat) : Nat → List Pair :=
  Nat.rec (motive := fun _ => Nat → List Pair) (fun _ => []) (fun _ again v =>
    if L ≤ v ∧ 0 < w then [] else
      match trial L d v P with
      | none => again (v*w)
      | some pair => pair :: again (v*w)) fuel
theorem walk_eq (L w d : Nat) (P : Nat → Bool) (fuel : Nat) :
    walk L w d P fuel = scan L w d P fuel := by
  induction fuel with
  | zero => rfl
  | succ n ih =>
    funext v
    change (if L ≤ v ∧ 0 < w then _ else match trial L d v P with
      | none => walk L w d P n (v*w) | some pair => pair :: walk L w d P n (v*w)) = _
    rw [ih,scan]
end WitegPrimitive
namespace WitegComputedConfig
open WitegForest WitegStrictPools
def forceBool {α : Type} (b : Bool) (f : Bool → α) :=
  match b with | false => f false | true => f true
theorem forceBool_eq {α : Type} (b : Bool) (f : Bool → α) : forceBool b f = f b := by
  cases b <;> rfl
end WitegComputedConfig
end
end

section
namespace WitegRejectedHorizon
open WitegForest
end WitegRejectedHorizon
end

section
namespace WitegDirective
open WitegForest WitegRejectedDispatch WitegRejectedHorizon WitegStrictPools
open WitegRawProducts WitegTreeTraversal
inductive Command where
  | failed | done | next (xs : List (Option State))
def cutoff (c : Config) (L : Nat) :=
  if c.residue then decide (2*L > 4*c.Z - 1) else decide (L ≥ c.Z)
def accepts (c : Config) (s : State) (d : Nat) : Command → Prop
  | .failed => True
  | .done => (WitegForest.visit c (d+1) s).unresolved=0
  | .next xs => (childrenCount (WitegForest.visit c d) xs).unresolved=0 →
     (WitegForest.visit c (d+1) s).unresolved=0
def children (go : State → Nat → Option Nat) : List (Option State) → Nat → Option Nat
  | [], v => some v
  | none::_, _ => none
  | some s::xs, v =>
    match go s v with | none => none | some tail => children go xs tail
theorem children_sound (c : Config) (d : Nat) (go : State → Nat → Option Nat)
    (ok : ∀s a b, go s a = some b → (WitegForest.visit c d s).unresolved=0)
    (xs : List (Option State)) (a b : Nat) (h : children go xs a = some b) :
    (childrenCount (WitegForest.visit c d) xs).unresolved=0 := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih =>
    cases x with
    | none => simp only [children] at h; contradiction
    | some x =>
      rw [children] at h
      cases value : go x a with
      | none => simp only [value] at h; contradiction
      | some tail =>
        rw [value] at h
        exact cons_closed _ _ _ (ok _ _ _ value) (ih tail h)
end WitegDirective
end

section
namespace WitegRawTerminals
open WitegForest WitegRawProducts WitegTerminalDyadicBound WitegTerminalTable WitegTerminalColumns WitegStrictPools
theorem raw_value (a b : Fraction) : Fraction.value (raw a b) = Fraction.value a * Fraction.value b := by
  simp only [Fraction.value,raw,Rat.mkRat_mul_mkRat,Int.natCast_mul]
theorem scaled_value {a b : Fraction} (h : scales a b) : Fraction.value a = Fraction.value b := by
  obtain ⟨k,hk,hn,hd⟩ := h
  simp only [Fraction.value,hn,hd,Int.natCast_mul,Rat.mkRat_mul_left (Nat.ne_of_gt hk)]
structure Packet where
  small : List Nat
  major : Fraction
def build (P : Nat → Bool) (cut : Nat) : Nat → Nat → Packet :=
  Nat.rec (motive := fun _ => Nat → Packet) (fun _ => ⟨[],Fraction.one⟩)
    (fun _ go x => if cut ≤ x then ⟨[],bound x⟩ else
      match go (2*x) with
      | ⟨xs,q⟩ => ⟨if P (x-1) then x::xs else xs,q⟩)
def column (c : Packet) : Column := ⟨c.small,Fraction.value c.major⟩
private theorem unit : Fraction.value Fraction.one = (1:Rat) := by decide +kernel
private theorem build_succ (P : Nat → Bool) (cut n x : Nat) :
    build P cut (n+1) x = (if cut ≤ x then ⟨[],bound x⟩ else
      match build P cut n (2*x) with
      | ⟨xs,q⟩ => ⟨if P (x-1) then x::xs else xs,q⟩) := rfl
theorem build_eq (P : Nat → Bool) (cut n x : Nat) :
    column (build P cut n x) = prepare P cut n x := by
  induction n generalizing x with
  | zero =>
    change (⟨[],Fraction.value Fraction.one⟩ : Column) = ⟨[],1⟩
    rw [unit]
  | succ n ih =>
    rw [build_succ,prepare]
    split
    · rfl
    · have h := ih (2*x)
      cases hx : build P cut n (2*x) with
      | mk xs q =>
        rw [hx] at h
        rw [← h]
        cases P (x-1) <;> simp [column]
def join (a b : Packet) : Packet := ⟨a.small++b.small,raw a.major b.major⟩
def table (w e cut : Nat) : Packet :=
  let z := 2^e
  let k := max 100 (z.log2+13)
  let i := max 5 ((z.log2+13)/w.log2)
  ((List.range (i+1)).map (w^·)).foldr
    (fun wi rest => join (build (WitegPrimitive.permit w) cut k (2*wi)) rest)
    ⟨[],Fraction.one⟩
def read (L : Nat) (xs : List Nat) (acc : Fraction) : Fraction :=
  xs.foldl (fun f x => if L ≤ x-1 then raw f (cost x) else f) acc
def valueAt (tail : Fraction) (p : Packet) (L : Nat) : Fraction :=
  read L p.small (raw tail p.major)
private theorem read_eq (L : Nat) (xs : List Nat) (a : Fraction) :
    Fraction.value (read L xs a) = Fraction.value a *
      prodBy (fun x => if L ≤ x-1 then Fraction.value (cost x) else 1) xs := by
  induction xs generalizing a with
  | nil => exact (Rat.mul_one _).symm
  | cons x xs ih =>
    simp only [read,List.foldl_cons] at *
    split
    · rename_i h
      simp only [prodBy,if_pos h,ih,raw_value,Rat.mul_assoc]
    · rename_i h
      simp only [prodBy,if_neg h,ih,Rat.one_mul]
private theorem app {α : Type} (f : α → Rat) (xs ys : List α) :
    prodBy f (xs++ys) = prodBy f xs * prodBy f ys := by
  induction xs with | nil => exact (Rat.one_mul _).symm | cons x xs ih => simp only [List.cons_append,prodBy,ih,Rat.mul_assoc]
local instance : Std.Associative (α := Rat) (·*·) := ⟨Rat.mul_assoc⟩
local instance : Std.Commutative (α := Rat) (·*·) := ⟨Rat.mul_comm⟩
private theorem join_eq (L : Nat) (a b : Packet) :
    eval L (column (join a b)) = eval L (column a) * eval L (column b) := by
  simp only [eval,column,join,raw_value,app]; ac_rfl
theorem value_eq (w e cut L : Nat) (tail : Fraction) :
    Fraction.value (valueAt tail (table w e cut) L) = tablePrice tail (prepareRow w e cut) L := by
  have folded (xs : List Nat) (k : Nat) :
      eval L (column (xs.foldr (fun wi b => join (build (WitegPrimitive.permit w) cut k (2*wi)) b)
        ⟨[],Fraction.one⟩)) =
      prodBy (eval L) (xs.map (fun wi => prepare (WitegDonorFilter.permitted w) cut k (2*wi))) := by
    induction xs with
    | nil =>
      simp only [List.foldr_nil,List.map_nil,prodBy,eval,column,unit,Rat.one_mul]
    | cons x xs ih =>
      simp only [List.foldr_cons,List.map_cons,prodBy,join_eq]
      rw [ih,build_eq,WitegPrimitive.permit_eq]
  unfold valueAt
  rw [read_eq,raw_value]
  calc _ = Fraction.value tail * eval L (column (table w e cut)) := by unfold eval column; ac_rfl
       _ = tablePrice tail (prepareRow w e cut) L := by
         unfold tablePrice table prepareRow
         rw [folded]
end WitegRawTerminals
end

section
namespace WitegDyadicDirective
open WitegForest WitegRawProducts WitegRawTerminals WitegDirective WitegStrictPools
open WitegRejectedDispatch WitegRejectedHorizon
def forceConfig {α : Type} (c : Config) (f : Config → α) :=
  forceNat c.w fun w => forceNat c.Z fun z => WitegComputedConfig.forceBool c.residue fun residue =>
  forceFraction c.base fun base => forceFraction c.tailCap fun tc =>
    f {c with w:=w,Z:=z,residue:=residue,base:=base,tailCap:=tc}
theorem forceConfig_eq {α : Type} (c : Config) (f : Config → α) : forceConfig c f = f c := by
  simp only [forceConfig,forceNat_eq,forceFraction_eq,WitegComputedConfig.forceBool_eq]
def forcePacket {α : Type} (p : Packet) (f : Packet → α) :=
  forceList p.small fun xs => forceFraction p.major fun b => f ⟨xs,b⟩
theorem forcePacket_eq {α : Type} (p : Packet) (f : Packet → α) : forcePacket p f = f p := by
  simp only [forcePacket,forceList_eq,forceFraction_eq]
end WitegDyadicDirective
end

section
namespace WitegPriceCache
open WitegForest WitegStrictPools
def build (price : Nat → Fraction) (first count : Nat) : List Fraction :=
  (List.range count).map (fun i => price (2^(first+i)))
def read (price : Nat → Fraction) (table : List Fraction) (first L : Nat) : Fraction :=
  let i := L.log2
  if first ≤ i ∧ 2^i=L then table[i-first]?.getD (price L) else price L
theorem read_eq (price : Nat → Fraction) (first count : Nat) :
    read price (build price first count) first = price := by
  funext L
  unfold read
  dsimp only
  split
  · rename_i h
    by_cases hi : L.log2-first<count
    · rw [build,List.getElem?_map,List.getElem?_range hi]
      simp only [Option.map_some,Option.getD_some]
      rw [Nat.add_sub_of_le h.1,h.2]
    · have out : count ≤ L.log2-first := by omega
      rw [build,List.getElem?_map,List.getElem?_eq_none (by simpa using out)]
      rfl
  · rfl
def force {α : Type} : List Fraction → (List Fraction → α) → α
  | [], k => k []
  | x::xs, k => forceFraction x fun y => force xs fun ys => k (y::ys)
theorem force_eq {α : Type} (xs : List Fraction) (k : List Fraction → α) : force xs k=k xs := by
  induction xs generalizing k with
  | nil => rfl
  | cons x xs ih => simp only [force,forceFraction_eq,ih]
def withTable {α : Type} (price : Nat → Fraction) (first count : Nat) (f : (Nat → Fraction) → α) :=
  force (build price first count) fun xs => f (read price xs first)
theorem withTable_eq {α : Type} (price : Nat → Fraction) (first count : Nat) (f : (Nat → Fraction) → α) :
    withTable price first count f = f price := by rw [withTable,force_eq,read_eq]
end WitegPriceCache
end

section
namespace WitegFastPermit
namespace Window
def binaryPowers (p : Nat) :=
  [2,3,5,7,11].all (fun a => WitegPrimitive.expStep a p ((p-1).log2+1) (p-1) == 1)
open WitegStrictPools WitegForest WitegDonorFilter
def expWindow (radix a m fuel : Nat) : Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat) (fun _ => 1%m) (fun _ go e =>
    forceNat (go (e/radix)) fun x => (x^radix * a^(e%radix))%m) fuel
private theorem reduced_power_mul (x r b m : Nat) :
    ((x%m)^r*b)%m = (x^r*b)%m := by
  calc
    _ = (((x%m)^r)%m*(b%m))%m := Nat.mul_mod _ _ _
    _ = ((x^r%m)*(b%m))%m := by rw [← Nat.pow_mod x r m]
    _ = _ := (Nat.mul_mod _ _ _).symm
theorem window_spec (radix a m fuel e : Nat) (pos : radix>0) (enough : e < radix^fuel) :
    expWindow radix a m fuel e = a^e % m := by
  induction fuel generalizing e with
  | zero => have ez : e=0 := by simpa using enough
            subst e
            rfl
  | succ n ih =>
    have half : e/radix < radix^n := (Nat.div_lt_iff_lt_mul pos).2 (by simpa [Nat.pow_succ] using enough)
    change forceNat (expWindow radix a m n (e / radix)) (fun x => (x^radix*a^(e%radix))%m) = _
    rw [forceNat_eq,ih _ half,reduced_power_mul,← Nat.pow_mul,← Nat.pow_add,Nat.div_add_mod']
def powers (k p : Nat) :=
  [2,3,5,7,11].all (fun a => expWindow (2^k) a p ((p-1).log2/k+1) (p-1) == 1)
theorem powers_eq (k : Nat) (hk : k>0) (p : Nat) : powers k p = binaryPowers p := by
  unfold powers binaryPowers
  apply congrArg (fun f : Nat → Bool => [2,3,5,7,11].all f)
  funext a
  rw [WitegPrimitive.expStep_eq, ← powMod, WitegSmallSieve.powMod_spec, window_spec]
  · exact Nat.pow_pos (by decide)
  · rw [← Nat.pow_mul]
    have enough : p-1 < 2^((p-1).log2+1) := by
      by_cases zero : p-1=0
      · simp [zero]
      · exact (Nat.log2_lt zero).mp (Nat.lt_succ_self _)
    apply Nat.lt_of_lt_of_le enough
    apply Nat.pow_le_pow_right (by decide)
    have eq := Nat.mod_add_div (p-1).log2 k
    have lt := Nat.mod_lt (p-1).log2 hk
    rw [Nat.mul_add]
    omega
def permit (k w p : Nat) :=
  if [2,3,5,7,11].any (fun a => p%a == 0) then false else
    decide (2100 ≤ p ∧ p ≠ w) && [3,5,7,19].all (fun q => (p+1)%q != 0) && powers k p
theorem permit_eq (k : Nat) (hk : k>0) : permit k = WitegPrimitive.permit := by
  funext w p
  simp only [permit,powers_eq k hk,binaryPowers,WitegPrimitive.permit]
end Window
open WitegForest
def gate (p : Nat) :=
  p%2!=0 && p%3!=0 && p%5!=0 && p%7!=0 &&
    (p+1)%3!=0 && (p+1)%5!=0 && (p+1)%7!=0
def mask := 12750362911881750600413245045650872120364550921628717940738
theorem concrete : (List.range 210).all (fun p => mask.testBit p == gate p) = true := by decide +kernel
theorem plus_congr (p r : Nat) (hr : r ∣ 210) : (p%210+1)%r=(p+1)%r := by
  rw [Nat.add_mod,Nat.mod_mod_of_dvd _ hr,← Nat.add_mod]
theorem mask_eq (p : Nat) : mask.testBit (p%210) = gate p := by
  have mem : p%210 ∈ List.range 210 := List.mem_range.mpr (Nat.mod_lt _ (by decide))
  have h := beq_iff_eq.mp (List.all_eq_true.mp concrete _ mem)
  rw [h]
  unfold gate
  simp only [Nat.mod_mod_of_dvd _ (show 2∣210 by decide), Nat.mod_mod_of_dvd _ (show 3∣210 by decide),
    Nat.mod_mod_of_dvd _ (show 5∣210 by decide), Nat.mod_mod_of_dvd _ (show 7∣210 by decide),
    plus_congr _ _ (show 3∣210 by decide),plus_congr _ _ (show 5∣210 by decide),plus_congr _ _ (show 7∣210 by decide)]
def permit (k w p : Nat) :=
  mask.testBit (p%210) && p%11!=0 && (p+1)%19!=0 &&
    decide (2100 ≤ p ∧ p≠w) && Window.powers k p
private theorem bools : ∀ a b c d e f g h i u v : Bool,
    (!a && !b && !c && !d && !f && !g && !h && !e && !i && u && v) =
      (if a || (b || (c || (d || e))) then false else u && (!f && (!g && (!h && !i))) && v) := by decide +kernel
theorem permit_eq (k : Nat) (hk : k>0) : permit k = WitegPrimitive.permit := by
  rw [←Window.permit_eq k hk]
  funext w p
  unfold permit Window.permit
  rw [mask_eq]
  simp only [gate,List.any_cons,List.all_cons,List.any_nil,List.all_nil,Bool.or_false,Bool.and_true]
  apply bools
end WitegFastPermit
end

section
namespace WitegHot
inductive Tree where
  | empty
  | node (p : Nat) (value : Bool) (left right : Tree)
end WitegHot
end

section
namespace WitegHotRun
open WitegForest WitegStrictPools WitegRawProducts WitegDirective WitegRejectedDispatch WitegRejectedHorizon WitegFastLookup WitegFiniteAbundance
def cands (F : Nat → Nat → Bool) (c : Config) (L : Nat) (tags : List Nat) :=
  (tagProducts L tags).flatMap fun d => WitegPrimitive.walk L c.w d (F c.w) (L.log2+1) d
def shortRaw (F : Nat → Nat → Bool) (c : Config) (L : Nat) (t : List Nat) (k : Nat) : Fraction :=
  let xs := ((List.range 6).take k).flatMap fun j => cands F c (L*2^j) t
  forcePairs xs fun future =>
    let cs := charges t future
    (t.map fun q => ceiling (max L (max (2*q-1) (floorFrom q
        (min (L*2^k) (defaultFloor c L q)) cs)))).foldl raw Fraction.one
end WitegHotRun
end

section
namespace WitegRadix
open WitegStrictPools WitegForest WitegDonorFilter
end WitegRadix
end

section
namespace WitegCut
open WitegForest WitegStrictPools WitegDirective WitegTreeTraversal
end WitegCut
end

section
namespace WitegRegions
open WitegForest WitegCut
structure Gate where
  depth : Nat
  state : State
  finish : Nat
end WitegRegions
end

section
namespace WitegWindowRegions
open WitegRegions WitegStrictPools WitegDirective WitegForest
end WitegWindowRegions
end

section
namespace WitegPricesRun
open WitegForest WitegStrictPools WitegRawProducts WitegDirective WitegRejectedDispatch WitegRegions
def canPrune (F : Nat → Nat → Bool) (price : Nat → Fraction) (c : Config) (s : State) (L k : Nat) :=
  forceFraction (price L) fun t =>
    (decide (2 ≤ L ∧ 0 < s.ratio.den ∧ 0 < c.base.den ∧ 0 < t.den)) &&
    forceFraction (WitegHotRun.shortRaw F c L s.tags k) fun a =>
      (raw (raw (raw (raw Fraction.one s.ratio) c.base) t) a).lt target
def action (F : Nat → Nat → Bool) (price : Nat → Fraction) (c : Config) (s : State) (digit : Nat) : Command :=
  if digit=0 then
    if !s.ratio.lt target then .done else .failed
  else forceNat (jumpOf s) fun L =>
    if digit=1 then
      if cutoff c L then .failed
      else forcePairs (WitegHotRun.cands F c L s.tags) fun xs => .next (checkedNext s L xs)
    else if canPrune F price c s L (digit-2) then .done else .failed
def decode (F : Nat → Nat → Bool) (price : Nat → Fraction) (c : Config) (depth : Nat) : State → Nat → Option Nat :=
  Nat.rec (motive:=fun _ => State → Nat → Option Nat) (fun _ _ => none)
    (fun _ go s bits => forceState s fun state => forceNat (bits/9) fun tail =>
       match action F price c state (bits%9) with
       | .failed => none | .done => some tail | .next xs => children go xs tail) depth
end WitegPricesRun
end

section
namespace WitegDyadicFast
open WitegForest WitegRejectedDispatch WitegRawProducts WitegRawTerminals WitegDyadicDirective
open WitegDirective WitegStrictPools WitegRegions
abbrev Upper (c : Config) (price : Nat → Fraction) :=
  ∀ L, 2 ≤ L → Fraction.value (terminalCap c L) ≤ Fraction.value (price L)
def fastTable (w e cut : Nat) : Packet :=
  let z := 2^e
  let k := max 100 (z.log2+13)
  let i := max 5 ((z.log2+13)/w.log2)
  ((List.range (i+1)).map (w^·)).foldr
    (fun wi rest => join (build (WitegFastPermit.permit 5 w) cut k (2*wi)) rest)
    ⟨[],Fraction.one⟩
theorem table_eq (w e cut : Nat) : fastTable w e cut = table w e cut := by
  simp only [fastTable, table, WitegFastPermit.permit_eq 5 (by decide)]
end WitegDyadicFast
end

section
namespace WitegSuperset
open WitegForest WitegDirective WitegFastLookup WitegFiniteAbundance WitegRejectedDispatch
def single (w p : Nat) :=
  WitegFastPermit.mask.testBit (p%210) && p%11!=0 && (p+1)%19!=0 &&
    decide (2100≤p ∧ p≠w) &&
      WitegFastPermit.Window.expWindow 32 3 p ((p-1).log2/5+1) (p-1)==1
theorem single_needed (w p : Nat) (h : WitegDonorFilter.permitted w p = true) : single w p=true := by
  rw [←congrFun (WitegPrimitive.permit_eq w) p,←WitegFastPermit.permit_eq 5 (by decide)] at h
  simp only [WitegFastPermit.permit,Bool.and_eq_true,WitegFastPermit.Window.powers,List.all_eq_true] at h
  simp only [single,Bool.and_eq_true]
  exact ⟨h.1,h.2 3 (by decide)⟩
theorem filterMapSub {α β : Type} (f g : α → Option β)
    (cover : ∀a b, f a=some b → g a=some b) (xs : List α) :
    (xs.filterMap f).Sublist (xs.filterMap g) := by
  induction xs with
  | nil => exact .slnil
  | cons a xs ih =>
    cases hf : f a with
    | none =>
      cases hg : g a with
      | none => simpa [hf,hg] using ih
      | some y => simpa [hf,hg] using ih.cons y
    | some b => simpa [hf,cover _ _ hf] using ih.cons_cons b
theorem flatMapSub {α β : Type} (f g : α→List β) (h : ∀a,(f a).Sublist (g a)) (xs : List α) :
    (xs.flatMap f).Sublist (xs.flatMap g) := by
  induction xs with
  | nil => exact .slnil
  | cons a xs ih => simpa only [List.flatMap_cons] using (h a).append ih
theorem cands_eq (P : Nat→Nat→Bool) (c : Config) (L : Nat) (ts : List Nat) :
    WitegHotRun.cands P c L ts = slabCandidates L c.w ts (P c.w) := by
  simp only [WitegHotRun.cands,WitegPrimitive.walk_eq,slabCandidates_eq_fast,fast]
theorem candidates_sub (P : Nat→Nat→Bool)
    (cover : ∀w p, WitegDonorFilter.permitted w p=true → P w p=true) (c : Config) (L : Nat) (ts : List Nat) :
    (candidates c L ts).Sublist (WitegHotRun.cands P c L ts) := by
  rw [cands_eq]
  unfold candidates slabCandidates
  apply flatMapSub
  intro d
  apply filterMapSub
  intro i b hit
  dsimp only at hit ⊢
  split at hit
  · rename_i cond
    rw [if_pos ⟨cond.1,cond.2.1,cond.2.2.1,cover _ _ cond.2.2.2⟩]
    exact hit
  · contradiction
theorem selections_mono {α : Type} {xs ys : List α} (sub : xs.Sublist ys) :
    ∀ z ∈ selections xs, z ∈ selections ys := by
  induction sub with
  | slnil => intro z hz; exact hz
  | cons a _ ih => intro z hz; exact List.mem_append_left _ (ih z hz)
  | cons_cons a _ ih =>
    intro z hz
    simp only [selections,List.mem_append,List.mem_map] at hz ⊢
    rcases hz with old | ⟨l,hl,rfl⟩
    · exact Or.inl (ih z old)
    · exact Or.inr ⟨l,ih l hl,rfl⟩
theorem next_mono (s : State) (L : Nat) {ps qs : List Pair} (sub : ps.Sublist qs) :
    ∀t∈checkedNext s L ps, t∈checkedNext s L qs := by
  intro t ht
  simp only [checkedNext,List.mem_map,admissibleChoices,List.mem_filter] at ht ⊢
  obtain ⟨choice,⟨comes,paid⟩,rfl⟩ := ht
  exact ⟨choice,⟨selections_mono sub _ comes,paid⟩,rfl⟩
def score {S : Type} (f : S→WitegTreeTraversal.Count) : Option S→Nat
  | none => 1 | some s => (f s).unresolved
theorem all_closed {S : Type} (f : S→WitegTreeTraversal.Count) (xs : List (Option S)) :
    (WitegTreeTraversal.childrenCount f xs).unresolved=0 ↔ ∀x∈xs, score f x=0 := by
  induction xs with
  | nil => simp [WitegTreeTraversal.childrenCount]
  | cons x xs ih =>
    cases x with
    | none =>
      change 1+_=0 ↔ _
      simp [score]
    | some s =>
      change (f s).unresolved+(WitegTreeTraversal.childrenCount f xs).unresolved=0 ↔ _
      simp only [Nat.add_eq_zero_iff,ih,List.forall_mem_cons,score]
theorem expand (c : Config) (s : State) (d L : Nat) (qs : List Pair) (hj : jumpOf s=L)
    (hcut : cutoff c L=false) (sub : (candidates c L s.tags).Sublist qs)
    (hc : (WitegTreeTraversal.childrenCount (visit c d) (checkedNext s L qs)).unresolved=0) :
    (visit c (d+1) s).unresolved=0 := by
  apply expand_or_prune c s d L _ hj hcut rfl
  apply (all_closed _ _).2
  intro x hx
  exact (all_closed _ _).1 hc x (next_mono s L sub x hx)
end WitegSuperset
end

section
namespace WitegSuperset
open WitegForest WitegDirective WitegHotRun WitegFiniteAbundance WitegRejectedDispatch WitegRejectedHorizon WitegStrictPools WitegRawProducts WitegRefinedPrices
private theorem positive {tags : List Nat} {f : Nat → Nat}
    (hf : ∀ q ∈ tags, 2 ≤ f q) : ∀ x ∈ tags.map (fun q => ceiling (f q)), 0 < x.den := by
  intro x hx
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hx
  have := hf q hq
  change 0 < f q - 1
  omega
private theorem mass_nonneg (xs : List Fraction) : 0 ≤ Fraction.ratProduct xs := by
  induction xs with
  | nil => decide
  | cons x xs ih => exact Rat.mul_nonneg (WitegRecordedBlock.nonnegative ..) ih
private theorem mono (tags : List Nat) (f g : Nat → Nat)
    (hf : ∀ q ∈ tags, 2 ≤ f q) (fg : ∀ q ∈ tags, f q ≤ g q) :
    Fraction.value (chargesPrice tags g) ≤ Fraction.value (chargesPrice tags f) := by
  unfold chargesPrice
  rw [Fraction.value_product _ (positive fun q h => Nat.le_trans (hf q h) (fg q h)),
      Fraction.value_product _ (positive hf)]
  induction tags with
  | nil => exact Rat.le_refl
  | cons q qs ih =>
    change Fraction.value (ceiling (g q)) * _ ≤ Fraction.value (ceiling (f q)) * _
    have hcap : Fraction.value (ceiling (g q)) ≤ Fraction.value (ceiling (f q)) := by
      simpa only [Fraction.value_eq_div, ceiling, cap] using cap_antitone (hf q (by simp)) (fg q (by simp))
    have rest := ih (fun p hp => hf p (List.mem_cons_of_mem _ hp)) (fun p hp => fg p (List.mem_cons_of_mem _ hp))
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right hcap (mass_nonneg _))
      (Rat.mul_le_mul_of_nonneg_left rest (WitegRecordedBlock.nonnegative ..))
theorem floor_anti (q : Nat) {xs ys : List Pair} (sub : xs.Sublist ys) (base : Nat) :
    floorFrom q base ys ≤ floorFrom q base xs := by
  induction sub generalizing base with
  | slnil => exact Nat.le_refl _
  | cons p _ ih =>
    change floorFrom q (updateFloor q base p) _ ≤ _
    apply Nat.le_trans (floorFrom_mono _ _ _) (ih base)
    unfold updateFloor
    split
    · exact Nat.min_le_left _ _
    · exact Nat.le_refl _
  | cons_cons p _ ih => exact ih (updateFloor q base p)
def floor (P : Nat→Nat→Bool) (c : Config) (L : Nat) (t : List Nat) (q k : Nat) :=
  floorFrom q (min (L*2^k) (defaultFloor c L q))
    (charges t (((List.range 6).take k).flatMap fun j => WitegHotRun.cands P c (L*2^j) t))
theorem floor_le (P : Nat→Nat→Bool) (cover : ∀w p, WitegDonorFilter.permitted w p=true → P w p=true)
    (c : Config) (L : Nat) (t : List Nat) (q k : Nat) : floor P c L t q k ≤ shortFloor c L t q k := by
  have more := flatMapSub (fun j => candidates c (L*2^j) t) (fun j => WitegHotRun.cands P c (L*2^j) t)
    (fun _ => candidates_sub _ cover ..) ((List.range 6).take k)
  apply floor_anti
  exact more.filterMap _
def cap (P : Nat→Nat→Bool) (c : Config) (L : Nat) (t : List Nat) (k : Nat) :=
  chargesPrice t (fun q => max L (max (2*q-1) (floor P c L t q k)))
theorem raw_cap (P : Nat→Nat→Bool) (c : Config) (L : Nat) (t : List Nat) (k : Nat) :
    scales (WitegHotRun.shortRaw P c L t k) (cap P c L t k) := by
  simp only [WitegHotRun.shortRaw,forcePairs_eq,cap,floor,chargesPrice,Fraction.product]
  exact foldRaw _ (same _)
theorem cap_bound (P : Nat→Nat→Bool) (cover : ∀w p, WitegDonorFilter.permitted w p=true → P w p=true)
    (c : Config) (L : Nat) (hl : 2≤L) (t : List Nat) (k : Nat) :
    Fraction.value (horizonCap c L t k) ≤ Fraction.value (cap P c L t k) := by
  apply mono
  · intro _ _
    exact Nat.le_trans hl (Nat.le_max_left ..)
  · intro q _
    exact Nat.max_le.mpr ⟨Nat.le_max_left .., Nat.le_trans (Nat.max_le.mpr
      ⟨Nat.le_max_left ..,Nat.le_trans (floor_le _ cover ..) (Nat.le_max_right ..)⟩) (Nat.le_max_right ..)⟩
end WitegSuperset
end

section
namespace WitegSuperset
open WitegForest WitegDirective WitegStrictPools WitegTreeTraversal WitegRejectedDispatch WitegRegions
end WitegSuperset
end

section
namespace WitegSingleExceptions
open WitegDonorFilter WitegSuperset
def moduli : List Nat := [8401,16531,38503,76627,141391,188191]
theorem failed_base_two : moduli.all (fun p => powMod 2 (p-1) p != 1) = true := by decide +kernel
def filter (w p : Nat) :=
  (decide (188191 < p) || !moduli.contains p) && single w p
theorem necessary (w p : Nat) (h : permitted w p=true) : filter w p=true := by
  have powTwo : powMod 2 (p-1) p = 1 := by
    simp only [permitted,Bool.and_eq_true,List.all_eq_true,beq_iff_eq] at h
    exact h.2 2 (by decide)
  have notIn : p ∉ moduli := by
    intro hm
    have bad := List.all_eq_true.mp failed_base_two _ hm
    simp [powTwo] at bad
  simp [filter,notIn,single_needed w p h]
end WitegSingleExceptions
end

section
namespace WitegDyadicSingle
open WitegForest WitegRejectedDispatch WitegRawProducts WitegRawTerminals WitegDyadicDirective
open WitegDirective WitegStrictPools WitegRegions
private theorem nonnegative (x : Fraction) : 0 ≤ Fraction.value x := WitegRecordedBlock.nonnegative ..
private theorem positive_of_lt {x : Fraction} (h : x.lt target = true) : 0 < x.den := by
  apply Nat.pos_of_ne_zero
  intro z
  simp [Fraction.lt,z] at h
theorem prune_sound (P : Nat → Nat → Bool) (cover : ∀ w p, WitegDonorFilter.permitted w p = true → P w p = true)
    (c : Config) (s : State) (price : Nat → Fraction) (up : WitegDyadicFast.Upper c price)
    (hp : 0 < c.tailCap.den) (d L k : Nat) (j : jumpOf s = L)
    (h : WitegPricesRun.canPrune P price c s L k = true) : (visit c (d+1) s).unresolved=0 := by
  simp only [WitegPricesRun.canPrune,forceFraction_eq,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨hL,hr,hb,_⟩,under⟩ := h
  have v := (Fraction.value_lt (positive_of_lt under) (by decide)).mp under
  have unit : Fraction.value Fraction.one = 1 := by decide +kernel
  simp only [raw_value,unit,Rat.one_mul,scaled_value (WitegSuperset.raw_cap P c L s.tags k),Rat.mul_assoc] at v
  apply WitegTerminalTable.prune c s d L k _ j hL hp (up L hL) hr hb
  apply Rat.not_le.mp
  intro reverse
  apply Rat.not_le.mpr v
  apply Rat.le_trans reverse
  apply Rat.mul_le_mul_of_nonneg_left _ (nonnegative _)
  apply Rat.mul_le_mul_of_nonneg_left _ (nonnegative _)
  exact Rat.mul_le_mul_of_nonneg_left (WitegSuperset.cap_bound P cover c L hL s.tags k) (nonnegative _)
theorem act_sound (P : Nat → Nat → Bool) (cover : ∀ w p, WitegDonorFilter.permitted w p = true → P w p = true) (c : Config) (price : Nat → Fraction) (up : WitegDyadicFast.Upper c price) (hp : 0 < c.tailCap.den)
    (s : State) (d digit : Nat) : accepts c s d (WitegPricesRun.action P price c s digit) := by
  simp only [WitegPricesRun.action,forceNat_eq,forcePairs_eq]
  split
  · cases h : s.ratio.lt target with
    | false => exact visit_lower _ _ _ (lower_decision c s h)
    | true => trivial
  · split
    · cases h : cutoff c (jumpOf s) with
      | true => trivial
      | false => exact WitegSuperset.expand c s d _ _ rfl h (WitegSuperset.candidates_sub P cover ..)
    · cases h : WitegPricesRun.canPrune P price c s (jumpOf s) (digit-2) with
      | false => trivial
      | true => exact prune_sound P cover c s price up hp d _ _ rfl h
theorem closes (P : Nat → Nat → Bool) (cover : ∀ w p, WitegDonorFilter.permitted w p = true → P w p = true) (c : Config) (price : Nat → Fraction) (up : WitegDyadicFast.Upper c price) (hp : 0 < c.tailCap.den)
    (d : Nat) (s : State) (a b : Nat) (h : WitegPricesRun.decode P price c d s a = some b) :
    (visit c d s).unresolved=0 := by
  induction d generalizing s a b with
  | zero => change none=some b at h; contradiction
  | succ d ih =>
    change forceState s (fun state => forceNat (a/9) fun tail =>
      match WitegPricesRun.action P price c state (a%9) with
      | .failed => none | .done => some tail
      | .next xs => children (WitegPricesRun.decode P price c d) xs tail) = some b at h
    simp only [forceState_eq,forceNat_eq] at h
    have good := act_sound P cover c price up hp s d (a%9)
    cases hc : WitegPricesRun.action P price c s (a%9) with
    | failed => simp only [hc] at h; contradiction
    | done => simpa only [hc,accepts] using good
    | next xs =>
      rw [hc] at good h
      exact good (children_sound c d _ ih xs _ b h)
def run (P : Nat → Nat → Bool) (w e : Nat) (m : Mode) (cut code : Nat) :=
  forceConfig (makeConfig w e m) fun c => forcePacket (WitegDyadicFast.fastTable w e cut) fun p =>
    WitegPriceCache.withTable (valueAt c.tailCap p) 11 (e+2-11) fun price =>
      c.valid && decide (0 < w ∧ 4 < cut ∧ 0 < c.tailCap.den) &&
      (WitegPricesRun.decode P price c (e+2) ⟨2048,[31,223,607],Fraction.one⟩ code == some 0)
theorem sound (P : Nat → Nat → Bool) (cover : ∀ w p, WitegDonorFilter.permitted w p = true → P w p = true)
    (w e : Nat) (m : Mode) (cut code : Nat) (h : run P w e m cut code = true) :
    (searchMode w e m).unresolved=0 := by
  simp only [run,forceConfig_eq,forcePacket_eq,WitegDyadicFast.table_eq,WitegPriceCache.withTable_eq,
    Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  obtain ⟨⟨valid,hw,hc,ht⟩,pass⟩ := h
  apply search_closed rfl valid
  apply closes P cover _ _ _ ht _ _ _ _ pass
  intro L hL
  rw [value_eq]
  exact WitegTerminalTable.table_bound _ _ _ _ _ hw hL hc ht
theorem guarded_sound (w e : Nat) (m : Mode) (cut code : Nat)
    (h : run WitegSingleExceptions.filter w e m cut code = true) :
    (searchMode w e m).unresolved=0 :=
  sound _ WitegSingleExceptions.necessary w e m cut code h
end WitegDyadicSingle
end

section
namespace WitegRankScan
def rank (eligible : Nat → Bool) (w : Nat) : Nat :=
  (List.range w).countP eligible
theorem rank_succ (eligible : Nat → Bool) (a : Nat) :
    rank eligible (a + 1) = rank eligible a + (eligible a).toNat := by
  rw [rank, List.range_succ, List.countP_append]
  cases h : eligible a <;> simp [rank, h]
def scan (eligible kept : Nat → Bool) (mask : Nat) : Nat → Nat → Nat → Option Nat
  | 0, _, r => some r
  | n+1, a, r =>
    if eligible a && (mask.testBit r != kept a) then none
    else scan eligible kept mask n (a+1) (r+(eligible a).toNat)
theorem append {eligible kept : Nat → Bool} {mask n m a r middle last : Nat}
    (left : scan eligible kept mask n a r = some middle)
    (right : scan eligible kept mask m (a+n) middle = some last) :
    scan eligible kept mask (n+m) a r = some last := by
  induction n generalizing a r with
  | zero =>
    simp [scan] at left
    subst middle
    simpa using right
  | succ n ih =>
    rw [Nat.succ_add, scan]
    rw [scan] at left
    split at left
    · contradiction
    · rename_i pass
      rw [if_neg pass]
      apply ih left
      simpa only [Nat.add_assoc, Nat.add_comm 1 n] using right
theorem sound {eligible kept : Nat → Bool} {mask n a w last : Nat}
    (checked : scan eligible kept mask n a (rank eligible a) = some last)
    (lo : a ≤ w) (hi : w < a+n) (hw : eligible w = true) :
    mask.testBit (rank eligible w) = kept w := by
  induction n generalizing a with
  | zero => omega
  | succ n ih =>
    rw [scan] at checked
    split at checked
    · contradiction
    · rename_i pass
      by_cases atStart : w = a
      · subst w
        simpa [hw] using pass
      · apply ih (a := a+1)
        · rwa [rank_succ]
        · omega
        · omega
end WitegRankScan
end

section
namespace WitegMaskTables
def registeredMask : Nat := 41052635689485834813971285855901189572338478006321352080933449704945434978069522636355609905368100562036191471001453253100706221379242085802983987080689543369098284324750464725765652269848353584891745007563673530422903720067220211671925723380881913117354216816927164818680950060727273027762785493662014245184228543245738413903755429886336282238629731702032
def trial : Nat := 18532718694937347965436097530510785296823609396441045793117318330092082290386068409865488609988797000768975161352971551183449189831128213401843942132763743125584936372389347993692214687901085347282697877066265401639080576328353511479745865318400000000000000000000000000000000000000
def eligible (w : Nat) : Bool :=
  decide (2626 ≤ w ∧ w % 4 = 1 ∧ Nat.gcd w trial = 1)
def baseTable : Nat := 645032541859120523936743771798941809359561876205535006912079437142434883464893894627774037186025200789880623259834754441482735623858287549553014249884265983802843621862066671423868698896348930076029846260493690282289324446028052986136219601024758393924734455021149173825064064787942012541235790821713283990928248144085143424198069579313337069513699834073390883953139366212365644198277063668734478241183343894115332667759148331003953299127190404629680471627582375303786352656581647391819011463335552857346918898524727855857037361916966200865755804514570255403576798166896733878105459812619877604614424299333462603482239657800829028052444347052047255749498398956322363718380954502392032653452967534670876165366784995402438219306610273581549365706503106599872565519113161476306036224583352310396480767221472391384616295443219770711838148192802499151966696941573348438550380797503413409680087249851467727349162046656948526405709570365073399778143089002083531326639272413499439062394806026213212095747977775951876688776280184852676129347004643996926705250343212285535445808549134465889956480582123976083481536874306160784692017819316386750011168771473076416602533199823041562819774149733603310679176285068433063640752815920900110795212868697277835451932677921842507873815423299012792012430419321864056580299839196055764491411218278422488149467398307422642461469581414398940716378269364352236164001804652647306182274787493728359657496713665961307934624708646283741103397725585653910832806323136487891366950866128992209618436775580824278552027553547925427359591493386225556932273063869868804349643125832050867878744486748115447229231299369788010668438363887824274470369937720687474648289410
def residueTable : Nat := 294630006769092595365860984047051438987014437596546232092467089990258849087639615988611126289850506400268282614390197087259907250923122863722894711503286922910369649558164724435608910480795062606978340141732033586857462321683207953912545142243357650702078573406575979686150312519788963248039001972419624186160583761813725945420939971068415250196509882440800777551704432345256068802290304024542912979786920948209509767415488701104402324666351333716092308271472740879342948281598048702892685638943616083508837707016405326346296874756236678043206000845791571355692434162509008498571624334606035407647294778875988893935658220648995086973199438025099950689417100302073342706344083912366862238342580425749210254157132580737124013211533451466999966204366971284811348079918720888436778010122305202623376121377390283693699144786957053561879820903324001864840906681737307843694118200508533629181128382808323299048588142368607132146608175636268047182734904557125891180783356280446292204705558729011772586172017251231614580684270822856654250839251013578333812402267075550007708275408896334427059766372861712024486002919479287578192652893449108176103889032336091300563344905305638582562414006617409742971330138581651353571701399076495975238210241558265251400756451924312651506184033749850015435861332375508181413853664978200218871387586009582308976625405469650395643866545847492211084379182356851015460439776869993103354312532237574232447923875266550980580840439907961240631501035101126337503723337873479888067656561145436505009858788245161664438516381775720759762331219331477373976065052329580274639298086600704
def strongerTable : Nat := 3364079978905018034028047035241140001435032084528696626157640088026247255296845787652810213679377848790930595258558351136882377815924510994511420568382449984215399335417497267285711726392819737436031736752299952171372293054102783517554352715952173203669180680717661539277593066209234045344523019841541651190225534067609487271653475361937125001461755975631370510097637455151519866152920909535622412154107585656965438873844471929258589427654214386499926588312520981718422608890962453348842182179997833737155902509950288804623976685363404609424699906995559365980071366480306640591687528955743235824233199749518762856014348072255635530678480633231603166541739217017215655715391210826016275558757172785368497412982550150470430729250333126531425589788538881468224161458563320709985325383131311105375423520226272257009064494369488082685243918232455207257996109275352704056725015476157069354561811082214249625980771160508364891985300412292939762945776140723363625551244608546457880894356317681287390359997216872314658178015029174519397780524672023054879623596538169404086538989299750411568060398338315468338987716460401657155302529401143411330006579973563992579950594119425022726478516141628827209708067997073374812364781476027461767754858990457585493194588579189979185244894706599655532035750429595613311179804555698123260164119086099957142497736303848091594813462234521344579790247614361665697468203350758790108277127451778563599833894588688605625443188591606168594954352563481573363846569665340768004549380940032691667280138145486574570339732385247088202318888143211873214395239449260023671676007740705044526793194731959962787055181514517970780422144
def tableIndex (w : Nat) : Nat := (w - 2629) / 4
def kept (w : Nat) : Bool :=
  !(baseTable.testBit (tableIndex w) || residueTable.testBit (tableIndex w) ||
    strongerTable.testBit (tableIndex w))
private abbrev audit := WitegRankScan.scan eligible kept registeredMask
private theorem block0 : audit 384 0 0 = some 0 := by decide +kernel
private theorem block1 : audit 384 384 0 = some 0 := by decide +kernel
private theorem block2 : audit 384 768 0 = some 0 := by decide +kernel
private theorem block3 : audit 384 1152 0 = some 0 := by decide +kernel
private theorem block4 : audit 384 1536 0 = some 0 := by decide +kernel
private theorem block5 : audit 384 1920 0 = some 0 := by decide +kernel
private theorem block6 : audit 384 2304 0 = some 3 := by decide +kernel
private theorem block7 : audit 384 2688 3 = some 29 := by decide +kernel
private theorem block8 : audit 384 3072 29 = some 50 := by decide +kernel
private theorem block9 : audit 384 3456 50 = some 75 := by decide +kernel
private theorem block10 : audit 384 3840 75 = some 96 := by decide +kernel
private theorem block11 : audit 384 4224 96 = some 119 := by decide +kernel
private theorem block12 : audit 384 4608 119 = some 141 := by decide +kernel
private theorem block13 : audit 384 4992 141 = some 160 := by decide +kernel
private theorem block14 : audit 384 5376 160 = some 185 := by decide +kernel
private theorem block15 : audit 384 5760 185 = some 205 := by decide +kernel
private theorem block16 : audit 384 6144 205 = some 228 := by decide +kernel
private theorem block17 : audit 384 6528 228 = some 250 := by decide +kernel
private theorem block18 : audit 384 6912 250 = some 268 := by decide +kernel
private theorem block19 : audit 384 7296 268 = some 294 := by decide +kernel
private theorem block20 : audit 384 7680 294 = some 315 := by decide +kernel
private theorem block21 : audit 384 8064 315 = some 337 := by decide +kernel
private theorem block22 : audit 384 8448 337 = some 359 := by decide +kernel
private theorem block23 : audit 384 8832 359 = some 380 := by decide +kernel
private theorem block24 : audit 384 9216 380 = some 400 := by decide +kernel
private theorem block25 : audit 384 9600 400 = some 422 := by decide +kernel
private theorem block26 : audit 384 9984 422 = some 442 := by decide +kernel
private theorem block27 : audit 384 10368 442 = some 459 := by decide +kernel
private theorem block28 : audit 384 10752 459 = some 477 := by decide +kernel
private theorem block29 : audit 384 11136 477 = some 495 := by decide +kernel
private theorem block30 : audit 384 11520 495 = some 514 := by decide +kernel
private theorem block31 : audit 384 11904 514 = some 537 := by decide +kernel
private theorem block32 : audit 384 12288 537 = some 562 := by decide +kernel
private theorem block33 : audit 384 12672 562 = some 584 := by decide +kernel
private theorem block34 : audit 384 13056 584 = some 600 := by decide +kernel
private theorem block35 : audit 384 13440 600 = some 622 := by decide +kernel
private theorem block36 : audit 384 13824 622 = some 641 := by decide +kernel
private theorem block37 : audit 384 14208 641 = some 659 := by decide +kernel
private theorem block38 : audit 384 14592 659 = some 679 := by decide +kernel
private theorem block39 : audit 384 14976 679 = some 701 := by decide +kernel
private theorem block40 : audit 384 15360 701 = some 720 := by decide +kernel
private theorem block41 : audit 384 15744 720 = some 740 := by decide +kernel
private theorem block42 : audit 384 16128 740 = some 761 := by decide +kernel
private theorem block43 : audit 384 16512 761 = some 775 := by decide +kernel
private theorem block44 : audit 384 16896 775 = some 792 := by decide +kernel
private theorem block45 : audit 384 17280 792 = some 813 := by decide +kernel
private theorem block46 : audit 384 17664 813 = some 832 := by decide +kernel
private theorem block47 : audit 384 18048 832 = some 857 := by decide +kernel
private theorem block48 : audit 384 18432 857 = some 877 := by decide +kernel
private theorem block49 : audit 384 18816 877 = some 892 := by decide +kernel
private theorem block50 : audit 384 19200 892 = some 915 := by decide +kernel
private theorem block51 : audit 384 19584 915 = some 935 := by decide +kernel
private theorem block52 : audit 384 19968 935 = some 957 := by decide +kernel
private theorem block53 : audit 384 20352 957 = some 973 := by decide +kernel
private theorem block54 : audit 384 20736 973 = some 991 := by decide +kernel
private theorem block55 : audit 384 21120 991 = some 1008 := by decide +kernel
private theorem block56 : audit 384 21504 1008 = some 1030 := by decide +kernel
private theorem block57 : audit 384 21888 1030 = some 1048 := by decide +kernel
private theorem block58 : audit 384 22272 1048 = some 1067 := by decide +kernel
private theorem block59 : audit 384 22656 1067 = some 1088 := by decide +kernel
private theorem block60 : audit 384 23040 1088 = some 1106 := by decide +kernel
private theorem block61 : audit 384 23424 1106 = some 1127 := by decide +kernel
private theorem block62 : audit 384 23808 1127 = some 1153 := by decide +kernel
private theorem block63 : audit 384 24192 1153 = some 1168 := by decide +kernel
private theorem block64 : audit 384 24576 1168 = some 1183 := by decide +kernel
private theorem block65 : audit 30 24960 1183 = some 1185 := by decide +kernel
private theorem tail65 : audit 30 24960 1183 = some 1185 := block65
private theorem tail64 : audit 414 24576 1168 = some 1185 :=
  WitegRankScan.append (n := 384) (m := 30) block64 tail65
private theorem tail63 : audit 798 24192 1153 = some 1185 :=
  WitegRankScan.append (n := 384) (m := 414) block63 tail64
private theorem tail62 : audit 1182 23808 1127 = some 1185 :=
  WitegRankScan.append (n := 384) (m := 798) block62 tail63
private theorem tail61 : audit 1566 23424 1106 = some 1185 :=
  WitegRankScan.append (n := 384) (m := 1182) block61 tail62
private theorem tail60 : audit 1950 23040 1088 = some 1185 :=
  WitegRankScan.append (n := 384) (m := 1566) block60 tail61
private theorem tail59 : audit 2334 22656 1067 = some 1185 :=
  WitegRankScan.append (n := 384) (m := 1950) block59 tail60
private theorem tail58 : audit 2718 22272 1048 = some 1185 :=
  WitegRankScan.append (n := 384) (m := 2334) block58 tail59
private theorem tail57 : audit 3102 21888 1030 = some 1185 :=
  WitegRankScan.append (n := 384) (m := 2718) block57 tail58
private theorem tail56 : audit 3486 21504 1008 = some 1185 :=
  WitegRankScan.append (n := 384) (m := 3102) block56 tail57
private theorem tail55 : audit 3870 21120 991 = some 1185 :=
  WitegRankScan.append (n := 384) (m := 3486) block55 tail56
private theorem tail54 : audit 4254 20736 973 = some 1185 :=
  WitegRankScan.append (n := 384) (m := 3870) block54 tail55
private theorem tail53 : audit 4638 20352 957 = some 1185 :=
  WitegRankScan.append (n := 384) (m := 4254) block53 tail54
private theorem tail52 : audit 5022 19968 935 = some 1185 :=
  WitegRankScan.append (n := 384) (m := 4638) block52 tail53
private theorem tail51 : audit 5406 19584 915 = some 1185 :=
  WitegRankScan.append (n := 384) (m := 5022) block51 tail52
private theorem tail50 : audit 5790 19200 892 = some 1185 :=
  WitegRankScan.append (n := 384) (m := 5406) block50 tail51
private theorem tail49 : audit 6174 18816 877 = some 1185 :=
  WitegRankScan.append (n := 384) (m := 5790) block49 tail50
private theorem tail48 : audit 6558 18432 857 = some 1185 :=
  WitegRankScan.append (n := 384) (m := 6174) block48 tail49
private theorem tail47 : audit 6942 18048 832 = some 1185 :=
  WitegRankScan.append (n := 384) (m := 6558) block47 tail48
private theorem tail46 : audit 7326 17664 813 = some 1185 :=
  WitegRankScan.append (n := 384) (m := 6942) block46 tail47
private theorem tail45 : audit 7710 17280 792 = some 1185 :=
  WitegRankScan.append (n := 384) (m := 7326) block45 tail46
private theorem tail44 : audit 8094 16896 775 = some 1185 :=
  WitegRankScan.append (n := 384) (m := 7710) block44 tail45
private theorem tail43 : audit 8478 16512 761 = some 1185 :=
  WitegRankScan.append (n := 384) (m := 8094) block43 tail44
private theorem tail42 : audit 8862 16128 740 = some 1185 :=
  WitegRankScan.append (n := 384) (m := 8478) block42 tail43
private theorem tail41 : audit 9246 15744 720 = some 1185 :=
  WitegRankScan.append (n := 384) (m := 8862) block41 tail42
private theorem tail40 : audit 9630 15360 701 = some 1185 :=
  WitegRankScan.append (n := 384) (m := 9246) block40 tail41
private theorem tail39 : audit 10014 14976 679 = some 1185 :=
  WitegRankScan.append (n := 384) (m := 9630) block39 tail40
private theorem tail38 : audit 10398 14592 659 = some 1185 :=
  WitegRankScan.append (n := 384) (m := 10014) block38 tail39
private theorem tail37 : audit 10782 14208 641 = some 1185 :=
  WitegRankScan.append (n := 384) (m := 10398) block37 tail38
private theorem tail36 : audit 11166 13824 622 = some 1185 :=
  WitegRankScan.append (n := 384) (m := 10782) block36 tail37
private theorem tail35 : audit 11550 13440 600 = some 1185 :=
  WitegRankScan.append (n := 384) (m := 11166) block35 tail36
private theorem tail34 : audit 11934 13056 584 = some 1185 :=
  WitegRankScan.append (n := 384) (m := 11550) block34 tail35
private theorem tail33 : audit 12318 12672 562 = some 1185 :=
  WitegRankScan.append (n := 384) (m := 11934) block33 tail34
private theorem tail32 : audit 12702 12288 537 = some 1185 :=
  WitegRankScan.append (n := 384) (m := 12318) block32 tail33
private theorem tail31 : audit 13086 11904 514 = some 1185 :=
  WitegRankScan.append (n := 384) (m := 12702) block31 tail32
private theorem tail30 : audit 13470 11520 495 = some 1185 :=
  WitegRankScan.append (n := 384) (m := 13086) block30 tail31
private theorem tail29 : audit 13854 11136 477 = some 1185 :=
  WitegRankScan.append (n := 384) (m := 13470) block29 tail30
private theorem tail28 : audit 14238 10752 459 = some 1185 :=
  WitegRankScan.append (n := 384) (m := 13854) block28 tail29
private theorem tail27 : audit 14622 10368 442 = some 1185 :=
  WitegRankScan.append (n := 384) (m := 14238) block27 tail28
private theorem tail26 : audit 15006 9984 422 = some 1185 :=
  WitegRankScan.append (n := 384) (m := 14622) block26 tail27
private theorem tail25 : audit 15390 9600 400 = some 1185 :=
  WitegRankScan.append (n := 384) (m := 15006) block25 tail26
private theorem tail24 : audit 15774 9216 380 = some 1185 :=
  WitegRankScan.append (n := 384) (m := 15390) block24 tail25
private theorem tail23 : audit 16158 8832 359 = some 1185 :=
  WitegRankScan.append (n := 384) (m := 15774) block23 tail24
private theorem tail22 : audit 16542 8448 337 = some 1185 :=
  WitegRankScan.append (n := 384) (m := 16158) block22 tail23
private theorem tail21 : audit 16926 8064 315 = some 1185 :=
  WitegRankScan.append (n := 384) (m := 16542) block21 tail22
private theorem tail20 : audit 17310 7680 294 = some 1185 :=
  WitegRankScan.append (n := 384) (m := 16926) block20 tail21
private theorem tail19 : audit 17694 7296 268 = some 1185 :=
  WitegRankScan.append (n := 384) (m := 17310) block19 tail20
private theorem tail18 : audit 18078 6912 250 = some 1185 :=
  WitegRankScan.append (n := 384) (m := 17694) block18 tail19
private theorem tail17 : audit 18462 6528 228 = some 1185 :=
  WitegRankScan.append (n := 384) (m := 18078) block17 tail18
private theorem tail16 : audit 18846 6144 205 = some 1185 :=
  WitegRankScan.append (n := 384) (m := 18462) block16 tail17
private theorem tail15 : audit 19230 5760 185 = some 1185 :=
  WitegRankScan.append (n := 384) (m := 18846) block15 tail16
private theorem tail14 : audit 19614 5376 160 = some 1185 :=
  WitegRankScan.append (n := 384) (m := 19230) block14 tail15
private theorem tail13 : audit 19998 4992 141 = some 1185 :=
  WitegRankScan.append (n := 384) (m := 19614) block13 tail14
private theorem tail12 : audit 20382 4608 119 = some 1185 :=
  WitegRankScan.append (n := 384) (m := 19998) block12 tail13
private theorem tail11 : audit 20766 4224 96 = some 1185 :=
  WitegRankScan.append (n := 384) (m := 20382) block11 tail12
private theorem tail10 : audit 21150 3840 75 = some 1185 :=
  WitegRankScan.append (n := 384) (m := 20766) block10 tail11
private theorem tail9 : audit 21534 3456 50 = some 1185 :=
  WitegRankScan.append (n := 384) (m := 21150) block9 tail10
private theorem tail8 : audit 21918 3072 29 = some 1185 :=
  WitegRankScan.append (n := 384) (m := 21534) block8 tail9
private theorem tail7 : audit 22302 2688 3 = some 1185 :=
  WitegRankScan.append (n := 384) (m := 21918) block7 tail8
private theorem tail6 : audit 22686 2304 0 = some 1185 :=
  WitegRankScan.append (n := 384) (m := 22302) block6 tail7
private theorem tail5 : audit 23070 1920 0 = some 1185 :=
  WitegRankScan.append (n := 384) (m := 22686) block5 tail6
private theorem tail4 : audit 23454 1536 0 = some 1185 :=
  WitegRankScan.append (n := 384) (m := 23070) block4 tail5
private theorem tail3 : audit 23838 1152 0 = some 1185 :=
  WitegRankScan.append (n := 384) (m := 23454) block3 tail4
private theorem tail2 : audit 24222 768 0 = some 1185 :=
  WitegRankScan.append (n := 384) (m := 23838) block2 tail3
private theorem tail1 : audit 24606 384 0 = some 1185 :=
  WitegRankScan.append (n := 384) (m := 24222) block1 tail2
private theorem tail0 : audit 24990 0 0 = some 1185 :=
  WitegRankScan.append (n := 384) (m := 24606) block0 tail1
theorem mask_eq_kept {w : Nat} (bound : w ≤ 24989) (hw : eligible w = true) :
    registeredMask.testBit (WitegRankScan.rank eligible w) = kept w := by
  exact WitegRankScan.sound (a := 0) (n := 24990) (last := 1185)
    tail0 (Nat.zero_le _) (by omega) hw
end WitegMaskTables
end

section
namespace WitegRejectedCover
open WitegForest WitegMaskTables
def ordinaryRows : List Nat := [
  2633, 2657, 2677, 2713, 2741, 2789, 2801, 2833, 2837, 2861, 2917, 2953,
  2969, 3041, 3089, 3137, 3209, 3217, 3221, 3229, 3301, 3313, 3329, 3373,
  3389, 3413, 3433, 3457, 3461, 3557, 3581, 3613, 3637, 3673, 3761, 3797,
  3821, 3853, 3889, 4001, 4021, 4049, 4057, 4129, 4133, 4153, 4201, 4217,
  4253, 4273, 4289, 4297, 4337, 4349, 4373, 4397, 4481, 4513, 4517, 4549,
  4561, 4597, 4649, 4729, 4733, 4801, 4813, 4861, 4877, 4889, 4909, 4933,
  4937, 4957, 4993, 5009, 5021, 5077, 5081, 5101, 5113, 5189, 5233, 5261,
  5309, 5413, 5437, 5477, 5501, 5521, 5573, 5653, 5669, 5693, 5737, 5741,
  5749, 5801, 5849, 5857, 5861, 5869, 5881, 5897, 5953, 5981, 6029, 6073,
  6089, 6101, 6133, 6173, 6197, 6221, 6257, 6269, 6277, 6317, 6329, 6361,
  6373, 6397, 6421, 6449, 6469, 6481, 6521, 6569, 6577, 6581, 6637, 6661,
  6673, 6709, 6733, 6737, 6761, 6781, 6793, 6829, 6841, 6857, 6869, 6917,
  6977, 7001, 7069, 7109, 7121, 7177, 7193, 7213, 7229, 7237, 7253, 7297,
  7309, 7333, 7349, 7369, 7393, 7417, 7477, 7481, 7529, 7537, 7541, 7573,
  7589, 7649, 7673, 7717, 7753, 7789, 7793, 7901, 7933, 7937, 7949, 7993,
  8009, 8053, 8069, 8093, 8101, 8161, 8209, 8233, 8237, 8269, 8273, 8293,
  8297, 8317, 8369, 8429, 8501, 8521, 8573, 8597, 8609, 8641, 8669, 8677,
  8681, 8689, 8693, 8737, 8741, 8761, 8821, 8837, 8849, 8861, 8893, 8929,
  8933, 8969, 9029, 9041, 9049, 9157, 9161, 9209, 9221, 9241, 9257, 9277,
  9337, 9341, 9349, 9377, 9397, 9461, 9473, 9497, 9521, 9533, 9601, 9629,
  9649, 9661, 9677, 9697, 9749, 9769, 9781, 9817, 9829, 9857, 9941, 9949,
  9973, 10009, 10061, 10093, 10141, 10169, 10177, 10193, 10253, 10289, 10301, 10313,
  10333, 10337, 10357, 10369, 10433, 10453, 10477, 10513, 10529, 10589, 10597, 10601,
  10613, 10657, 10709, 10733, 10753, 10781, 10837, 10853, 10861, 10889, 10909, 10949,
  10973, 10993, 11057, 11069, 11113, 11117, 11149, 11161, 11173, 11177, 11197, 11257,
  11261, 11317, 11321, 11353, 11369, 11393, 11437, 11489, 11497, 11549, 11617, 11621,
  11657, 11677, 11681, 11689, 11701, 11789, 11801, 11813, 11821, 11833, 11909, 11941,
  11953, 11969, 11981, 12037, 12041, 12049, 12073, 12097, 12101, 12109, 12113, 12149,
  12157, 12197, 12269, 12277, 12281, 12289, 12301, 12329, 12373, 12401, 12409, 12413,
  12437, 12457, 12517, 12553, 12569, 12577, 12589, 12613, 12637, 12641, 12653, 12689,
  12697, 12713, 12721, 12757, 12781, 12809, 12829, 12841, 12853, 12889, 12893, 12941,
  12973, 13001, 13009, 13033, 13049, 13093, 13109, 13121, 13177, 13241, 13249, 13297,
  13309, 13381, 13397, 13417, 13421, 13441, 13457, 13469, 13477, 13513, 13537, 13553,
  13577, 13597, 13613, 13633, 13649, 13681, 13693, 13697, 13709, 13721, 13757, 13781,
  13829, 13841, 13873, 13877, 13901, 13913, 13921, 13933, 13997, 14009, 14081, 14149,
  14153, 14177, 14197, 14221, 14249, 14293, 14341, 14389, 14401, 14437, 14461, 14489,
  14533, 14537, 14549, 14557, 14561, 14621, 14629, 14633, 14653, 14669, 14713, 14717,
  14741, 14813, 14869, 14929, 14957, 14969, 15013, 15017, 15061, 15073, 15077, 15101,
  15121, 15137, 15149, 15161, 15173, 15217, 15233, 15241, 15269, 15313, 15373, 15377,
  15401, 15413, 15461, 15473, 15493, 15541, 15569, 15581, 15601, 15629, 15649, 15661,
  15737, 15761, 15773, 15809, 15817, 15877, 15881, 15889, 15913, 15937, 16001, 16033,
  16061, 16073, 16097, 16141, 16189, 16217, 16229, 16253, 16273, 16301, 16333, 16349,
  16381, 16417, 16421, 16433, 16477, 16481, 16493, 16553, 16561, 16573, 16633, 16649,
  16657, 16661, 16693, 16741, 16829, 16889, 16901, 16937, 16981, 16993, 17021, 17033,
  17053, 17077, 17093, 17117, 17137, 17189, 17209, 17257, 17317, 17321, 17333, 17341,
  17377, 17389, 17401, 17417, 17489, 17497, 17509, 17569, 17597, 17609, 17657, 17669,
  17681, 17729, 17737, 17761, 17789, 17881, 17909, 17921, 17957, 17977, 17981, 17989,
  18013, 18041, 18049, 18061, 18089, 18097, 18133, 18149, 18169, 18181, 18217, 18229,
  18257, 18269, 18289, 18313, 18329, 18341, 18353, 18397, 18401, 18413, 18433, 18457,
  18461, 18481, 18493, 18517, 18521, 18553, 18593, 18617, 18637, 18701, 18713, 18749,
  18757, 18793, 18797, 18869, 18917, 18973, 19001, 19069, 19073, 19081, 19121, 19157,
  19181, 19213, 19237, 19273, 19289, 19301, 19309, 19333, 19373, 19417, 19421, 19429,
  19433, 19441, 19457, 19469, 19489, 19541, 19577, 19597, 19609, 19681, 19709, 19717,
  19753, 19777, 19793, 19841, 19853, 19861, 19889, 19937, 19949, 19961, 19973, 19993,
  19997, 20021, 20089, 20101, 20113, 20129, 20149, 20161, 20173, 20177, 20233, 20249,
  20269, 20333, 20353, 20357, 20369, 20389, 20393, 20441, 20477, 20509, 20521, 20533,
  20549, 20593, 20641, 20681, 20693, 20717, 20753, 20773, 20789, 20809, 20849, 20857,
  20873, 20897, 20921, 20981, 21001, 21013, 21017, 21061, 21089, 21101, 21121, 21157,
  21169, 21193, 21221, 21277, 21313, 21317, 21341, 21377, 21397, 21401, 21433, 21481,
  21493, 21517, 21521, 21529, 21557, 21569, 21577, 21613, 21617, 21649, 21661, 21673,
  21701, 21713, 21737, 21757, 21773, 21817, 21821, 21841, 21881, 21893, 21929, 21937,
  21961, 21977, 21997, 22013, 22037, 22073, 22093, 22109, 22129, 22133, 22153, 22157,
  22229, 22273, 22349, 22369, 22381, 22397, 22409, 22433, 22469, 22481, 22501, 22541,
  22573, 22669, 22709, 22717, 22721, 22769, 22777, 22817, 22877, 22901, 22921, 22937,
  22961, 22973, 23021, 23029, 23041, 23053, 23081, 23173, 23189, 23197, 23201, 23209,
  23269, 23293, 23297, 23321, 23357, 23369, 23417, 23473, 23537, 23549, 23557, 23561,
  23581, 23593, 23609, 23629, 23669, 23689, 23741, 23753, 23773, 23789, 23801, 23813,
  23833, 23857, 23873, 23893, 23909, 23917, 23929, 23957, 23977, 23981, 24001, 24029,
  24077, 24097, 24109, 24113, 24121, 24133, 24137, 24169, 24181, 24197, 24281, 24317,
  24337, 24373, 24421, 24473, 24517, 24533, 24593, 24677, 24697, 24709, 24733, 24749,
  24781, 24793, 24809, 24821, 24841, 24889, 24953, 24977, 24989]
def sixHoleRows : List Nat := [
  2689, 2729, 2753, 2957, 3037, 3061, 3253, 3257, 3593, 3677, 3733, 4073,
  4637, 5273, 5333, 5657, 5813, 6053, 6217, 6301, 6553, 6701, 6997, 7489,
  7517, 7757, 7817, 7873, 7877, 8941, 9133, 9433, 10321, 10957, 12377, 12433,
  12821, 12917, 13229, 13729, 14029, 14173, 14281, 14449, 14797, 15277, 15329, 15641,
  15749, 15901, 16361, 16369, 16453, 16529, 17041, 17581, 18077, 19381, 19477, 19553,
  19913, 20297, 20749, 21269, 21589, 22453, 22621, 22741, 22993, 23333, 23677, 23869,
  24481]
private def encode : List Nat → Nat
  | [] => 0
  | w :: ws => (2 ^ tableIndex w) ||| encode ws
private theorem encoded_mem (ws : List Nat) (k : Nat) (h : (encode ws).testBit k = true) :
    ∃ w ∈ ws, tableIndex w = k := by
  induction ws with
  | nil => simp [encode] at h
  | cons w ws ih =>
    simp only [encode, Nat.testBit_or, Nat.testBit_two_pow,
      Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with hw | ht
    · exact ⟨w, List.mem_cons_self, hw⟩
    · obtain ⟨v, hv, hk⟩ := ih ht
      exact ⟨v, List.mem_cons_of_mem _ hv, hk⟩
private theorem ordinary_bits : encode ordinaryRows = baseTable := by decide +kernel
private theorem hole_bits : encode sixHoleRows = residueTable ||| strongerTable := by decide +kernel
private def canonical (w : Nat) : Bool := 2629 + 4 * tableIndex w == w
private theorem ordinary_recover : ordinaryRows.all canonical = true := by decide +kernel
private theorem hole_recover : sixHoleRows.all canonical = true := by decide +kernel
private theorem recover {ws : List Nat} {w : Nat} (lo : 2626 ≤ w) (res : w % 4 = 1)
    (keys : ws.all canonical = true) (h : (encode ws).testBit (tableIndex w) = true) : w ∈ ws := by
  obtain ⟨v, hv, hk⟩ := encoded_mem ws _ h
  have key := List.all_eq_true.mp keys v hv
  have hvkey : 2629 + 4 * tableIndex v = v := beq_iff_eq.mp key
  rw [hk] at hvkey
  have hwkey : 2629 + 4 * tableIndex w = w := by unfold tableIndex; omega
  rwa [← hwkey, hvkey]
theorem covers {w : Nat} (lo : 2626 ≤ w) (res : w % 4 = 1) (rej : kept w = false) :
    w ∈ ordinaryRows ∨ w ∈ sixHoleRows := by
  unfold kept at rej
  have bits : baseTable.testBit (tableIndex w) = true ∨
      (residueTable ||| strongerTable).testBit (tableIndex w) = true := by
    rw [Nat.testBit_or]
    simpa only [Bool.not_eq_false', Bool.or_eq_true, or_assoc] using rej
  rcases bits with b | h
  · exact Or.inl (recover lo res ordinary_recover (ordinary_bits ▸ b))
  · exact Or.inr (recover lo res hole_recover (hole_bits ▸ h))
def RowsClosed : Prop :=
  (∀ w ∈ ordinaryRows, (searchMode w 53 .ordinary).unresolved = 0) ∧
  (∀ w ∈ sixHoleRows, (searchMode w 53 .sixHoles).unresolved = 0)
theorem of_rows (closed : RowsClosed) {w : Nat} (lo : 2626 ≤ w)
    (res : w % 4 = 1) (rej : kept w = false) :
    ∃ e : Nat, e ≤ 53 ∧ ((searchMode w e .ordinary).unresolved = 0 ∨
      (searchMode w e .sixHoles).unresolved = 0) := by
  refine ⟨53, Nat.le_refl _, ?_⟩
  rcases covers lo res rej with ho | hh
  · exact Or.inl (closed.1 w ho)
  · exact Or.inr (closed.2 w hh)
theorem row_counts : ordinaryRows.length = 849 ∧ sixHoleRows.length = 73 := by decide +kernel
def RowProofs (mode : Mode) : List Nat → Prop
  | [] => True
  | w :: ws => (searchMode w 53 mode).unresolved = 0 ∧ RowProofs mode ws
private theorem all_of_rowProofs {mode : Mode} {ws : List Nat} (proofs : RowProofs mode ws) :
    ∀ w ∈ ws, (searchMode w 53 mode).unresolved = 0 := by
  induction ws with
  | nil => simp
  | cons head tail ih =>
    intro w hw
    rcases List.mem_cons.mp hw with rfl | ht
    · exact proofs.1
    · exact ih proofs.2 w ht
theorem assemble (ordinary : RowProofs .ordinary ordinaryRows)
    (holes : RowProofs .sixHoles sixHoleRows) : RowsClosed :=
  ⟨all_of_rowProofs ordinary, all_of_rowProofs holes⟩
end WitegRejectedCover
end

section
namespace WitegNumericInstructions
open WitegForest WitegRejectedCover
def expand (word : Nat) : Nat :=
  let read := Nat.rec (motive := fun _ => Nat → Nat) (fun _ => 0)
    (fun _ next value =>
      if value = 0 then 0
      else if value.testBit 0 then 8 + 9 * next (value >>> 1)
      else (if value.testBit 1 then 1 else 0) + 9 * next (value >>> 2))
  read (word.log2+1) word
def test (mode : Mode) (w cell : Nat) : Bool :=
  WitegDyadicSingle.run WitegSingleExceptions.filter w 53 mode
    (2^(cell % 128)) (expand (cell >>> 7))
theorem single (mode : Mode) (w cell : Nat) (h : test mode w cell = true) :
    (searchMode w 53 mode).unresolved = 0 :=
  WitegDyadicSingle.guarded_sound _ _ _ _ _ h
def verify (mode : Mode) : List Nat → List Nat → Bool
  | [], [] => true
  | w :: ws, c :: cs => test mode w c && verify mode ws cs
  | _, _ => false
theorem rows (m : Mode) (ws cs : List Nat) (h : verify m ws cs = true) : RowProofs m ws := by
  induction ws generalizing cs with
  | nil => trivial
  | cons w ws ih =>
    cases cs with
    | nil => contradiction
    | cons c cs =>
      simp only [verify,Bool.and_eq_true] at h
      exact ⟨single m w c h.1, ih cs h.2⟩
end WitegNumericInstructions
end

/- Exact natural-number certificate representation: sess-20261214-0606-b3e8.
Original certificates retain their authorship. The decoder uses only
natural-number arithmetic and structural recursion. -/
namespace E1052H3B3e8.NumericPacking

def unpack (fuel code : Nat) : Nat :=
  match fuel with
  | 0 => 0
  | k+1 => if code <= 1 then 0 else
      let z := (0x6f73000001d53000006ea3000003b530000ddf5400075d6b5000d7fd550000d1f5400ff6adb60004000050000008920000da004000080004000000332000040014000df77b500003aeb40000047b3000fffeb500001e0040000e800400000f7e3000007773000ef7fd5000db5de50000006330000fd6b400000d5a30000da0340000f6bb400006eba40000eefb400000dd1300003c01400007fd54000fbfea50000776b40000f6d740000083b30000e8034000bbb7b50fbeaed670000780340000000630000f7fb400ead1d760000f7d740000faeb40000feba40debbbdd70000f5d540000076b40000ea0340000003220000083a3000004773000ffabb50000debb40000003520000006c2000000342000008ed30000ea00400feffab60000fdbb4000008db30000fab540000fed540000fefb4000ff6ad5000075bb40000ed6b40000fd5b40000fef540000e8eb400000f77300f6badb600000dfa30000000220000feb540000fab7400000036200ebab5b60000fdb540000003d20000dfd74000075d74000feffb5000006d13000008eb3000000ec20000fbfa4000ff7ab50000d6ed400ff6ffb600001e0340000dfea40000077a36d6beaed80000ed7a400000fd13000007573000006da3000000c42000fed5b50000efbb4000006dd30000fb5b40000683a40000075b40000ebeb40000fad74000005ba30000deed40000feab40000d77a40000001820000001320000047a300fffeab6000fb5d650000075a30000defb40000def540000dadb400007bea400006dbb40000faea40f7bead170000476b40000f5f5400000f7530000df51400000dae30000eb6b40000004420000eaf5400000aed3000d6d1b500000bb73000ed7d55fed5b6ed800000eff30000063b30000d6d140000ebb540000efeb40000003a4000007bb30000efa8400000afb300000faa300000dad30000aeb5400000a0330000fb6b4000000f820000ed7b40000ebea4000f6ef7500000d4130000db5b40000eff5400000fbb3000efabb50000076d300000d7630000077530edef5dd700000efe300000fa3300000007400003c07400000fb73000007763006beaed600000f41300ff7fd560000007b3000000e020000effb40000f7ff40000eadd4000eef7b5000d5ddb500000eb6300000078200000780300000a3b30000007540000d6fb4000000302000000a820000ea3a400000df630000df7b40000f7fd40000ff6b4fb6fab5b800f56ed260000efb54000000034000006db30000d777400df576b60000faba400000dab30000d6fa4001b7b7b60000ebbb40000000420000f7f5400007df74000006d7300000c0730000008e2000006f630000da3b40000fffb4000eaeed50000df574000000312000fab5b50000475b400000dd630000068030000ff6a40000eafb40000007a30000f6ba400000db73000001ba30000d75a400000077300000f0130000f6fb400000c7b300000d633000ed75b500000060200000f6830000ef7b400000aba3000007fd30000009b2000feffa50000effa400000ded30000068330000003b3000007da300000f6d3007aeef760000feff4000001da30000d76b40000dff5400000c01300000dea300000d4730dbab5b2700000fd630000046d3000defab5000000f12000ff7fd5000006fa30000001b30000eaeb40000f57540000da3a40000003a3000df57550000008d200000dfd300000f4730000fd7540000077b30000edb54000000372000ffffa500000d6d300000ed5300000edb300000f5630ffff7ff7000ffbfe5000fffea5000f56ed500000efd30000040030000d7da40000ebab400000e8030000fabb400000dfb30000fdab400000f6a30000eadb40000eb68400000ea0300000e8330000040730db6b5b270000fffd400000dd53000007b530000daeb400000c75300000ffe300000f513000006ba30000d75b400000a3a37db6b5b3800000da03000000ba200000f5a3000000402000006f5300000dd7300000ed13000ef5dd500000fb6300000eeb300000d013000000d82000ffffb500000f7d30000fbea400000fa8300dbab5b6000000014000004013000000c6200000d68300000bb53000000e32000fdff5500000dff300d5b6ed600000eb73000006bb30000003c20000ead14000ffff55000007ff30000f7d540000004620000000620000047530000eaed400000800307bdf568700000768300000dba30000d7d540000ffab400000f5b30000fffe40dbdebbb700000bbb30000ed7540000000730000efab400000ead30000003b200000075300000eda30000ffb5400000adb3000000c1200000f7a300000803300000dda3000df5685000006fb3000001d630000000330000ab5b400000f7b3000006eb30000001e2000000a02000007d5300000eed30000eef7400000f573000debbb500000eb5300000076200000fdb30d1b7b7b700000d7a300000ddb300000d6b300000001300000d7b300000ed63000000c7200000ebb300000ea3300000ff63000000ee2000000003000000f4200000aeb30000075b3000000d4200000fda30000076b300000fed300000fd730000006e2000000ad27db6b5b2800000efa300000db5300007b7b40000007d200000da33000d777b500000063200000083200000dbb3000000802000000412000006ed300000ffa300000fb53000000004000000de200000ff7300000d1b300000feb307db6b5b700000d5b300000df730ef7d5a3700000ffb30000001b200000deb300000ef5300000d77300000fd5300000eba300000fea3000ef7d5500000f6b300000047200000ff5300000007200000efb30000006d200db6b5b60000003a20000db6b40000007a200000d753000000b52000000772000000e8200000ed7300000003200000fab30000ffff400000df53000000012000000682000000a32000000ab2000000dd2000000fe2000000fd2000000f6200000ef73000000d12000000bb20000005b2000000d620000007520000007b2000000ed2000000fa2000000da2000000fb20000006b2000000ea2000000d52000000f72000000002000000db2000000f52000000eb2000000d72000000ff20000000f10000000e10000000d10000000c10000000b10000000a1000000091000000081000000071000000061000000051000000041000000031000000021000000011000000001 >>> (36 * (code % 512))) % 0x1000000000
      (z >>> 4) + (unpack k (code >>> 9) <<< (4 * (z % 16)))
def d (code : Nat) : Nat := unpack (Nat.log2 code + 1) code

end E1052H3B3e8.NumericPacking

section
namespace WitegNumericInstructions
open WitegForest WitegRejectedCover
open E1052H3B3e8.NumericPacking
def ordinary0 : List Nat := [d 0x83d6611258ec30851a0cc3c061309dce611e0dc16120e9541a5b0f4703e79b9a28a43f02bda3ab1e3c1c625e400512e28202027b67a68db78530d868fce8,d 0x1528654a1b0d8a174118f758a5ff0c874282932721901183e347c29149a07c4b2b988287063115b87e2c80424625ddce101229074765a34850b90eae8ac60a2001b024c05110ad0711d81b7a131a420040d,d 0x89ef430403dc9cae19cf5dc358f83939d7250bc79d834805ee5f01899ecf6470eb926f0c8e944010a0188826088689a7a2f9202ece4b0f8362f51855d213141b88aaf008342a82038d51b845481cb265308fdd41c32638920b0c83969ca,d 0xfb0c82ceca846dbd129089405ab324ec08140640c35039a1fbb03e0aca3560928c60015b02c3210cd80c1c07a90685c985c09c5ce75c7b5302e173f439b10f01c35ed268a40e132e010325d2d1258a03,d 0x6880ea73e1304b12f699ea6109510c772d124c009,d 0x106ca4dc0b21bc86536f74a89417102eb0a1d020506ae43104a7cba0e120cf2a1f10c8c2d05214293741f2f65ef2e0943864281e0770720d783e0d2d8c6d217af8fc1d0fb408cf863052580e28970a08067e63a5bfca,d 0x50336b52d9a803237b96009217374c4147800901f1aa00289714124c00b,d 0x68a6b574406346222dc7a6b0353cae2915049439b0a06c041fec0d01471edc2448eb250443cc61688ad62d3f85af83c022401a908c90ce8275c2980a5079a75226326cac4e3d711e3da17110285b2f2d1258a03,d 0x1328210a0b06948b916ee2550e7908b3d4c21ee9185a0a0a86b38c62d973db472f858ed604f0c5a009,d 0x2a84a058f9673b06c040404848201d5188c88d98f0488e5530d5e90920021c74191a420040a,d 0x3de0b19c3e16580362e26358cd65df254fc3a8b12aec521210814b6340908d8e0708881b3a727840c61f098ad9c75e7124c00a,d 0x1019c0a06a000ea1422778181401048d5c44341274d6024a0207e9873a484cf9ab8ed103008b3c32a623be97e0443e74040a,d 0x858683f28d144a262906814580ec62233f1c0008c47c324a241b35826128e0898885be3d1fa75d7391d4c82501fc14e0a1f89df60f,d 0x4ca563d01e6015c38005e33118dd1ad375800c40022804d482c78f40cb5204c02a4505a3026226907ee8235f8186be0074502e2e600051207258349e067b4ec82161027d1c061c0307451038467ac906a28142214b183a2c08954403103b6458171f849aa1d208682cca17035702e0cf3d2c5c170645a122b8a08080188dc0a10108161122,d 0x41e6bf0ae4241a178c6586101010261b121282011084c4b2ea03ac1a93d09d4449034f0c5a00f,d 0xa04d64a3b2708a015206e5211f888954763913484581a04c4a237745d1c47250d87af53d290f82b0a8b9702ec4080acb185bfc20c818840cc35008f4329714101013d0dc003b40,d 0x106a302c29e48682e501386d0a93050b4001923848f51d5a944a2005a8f55c1d0b8a0b6140ec20501d140407c291b050b66370ae1ba046c828380d4a304b25b3f860f2687f81c28981715c30581180c541ec492a47895b0682e990c741402c279e02e205a8685be2199d015d72d02df13f85ba5bff2,d 0x83cd606178696b7deda4c0e1361073a210988e863a7800ad9c75e7124c008,d 0x503362b9fc4aee1a88c225e2b03a9f6a04c243075050388612500f37f69538b46947e7124c00d,d 0xa06d8f62ab6a462d2fa91c6000407cd59ec833d4d8f099f0569110df8529714124c00e,d 0x42456235633e9a220362ff3694048667250402f19a50d40fc80696c680d2106a6e46109740e142e0b3661355a18ee5a20200d80c43e74040b,d 0xd13ac3b1787320d72094d37f4c20049e780bc487425361b01c9a13284329714124c00b,d 0x5506b198a0796d0e584a40a0e765367c3d04f221e00871aa0d4908c7a0716828d76eac8e03be33143b50642785c6ac9274902d034f0c5a00f,d 0x1ef290947fa08681456350d800701524c3a5e0bbc8443e0d4c85b2f2d124c00a,d 0x7411140c18f2202f2ad0c772d1258a05,d 0x8047e06187011a137110c0c9c12959a89c0b0191c140a11b1c103104be0a71f89df608,d 0x995149305030b213368a80f5952050ab6fac828fcbda4749a008,d 0x418652b1b844641d25052130c80426167280264c70391040ca12a7d6c134c86c5f160530830464d86e08900d96c28552506d9c578292a5ccb2c07e82042c84ac006bfb1084700d6846ba90a1a1a00b,d 0x2a84a5ec28a1e88d4f967450ac64420903737aa2181dae0618034e7ab1e3c81a15b80d8d8272c34c1a24590a0782906854b22206e6f0ba8c6a1c5642274902d034f0c5a00f,d 0x20f1e05cac2402b7834170b0bc308c250a4300e20c94210439a90da1816a40283e31000ae1824634304509283257e14a5c5040af881d0120d8243a5423ba5bf40,d 0x2077d3c05a0b100cb221df705c1aec210502c4214325b0131024c5eca81068560f39d38408c08844e898738281847092bc2647e00286a0d4db11a8e40d8604a8b3e8785a1930bb84a1b80074040f,d 0x20d06251991075a093672c9c9bdc3bc7888f3940703cb40b4f0c5a008,d 0x81d3e122c62846002108c47ab27ab4026f05091f81b6184f1c5f709200ef8028001842182023e1565fd405451700530e7180a8d21f138495ae21338886824eead4ca53c08be2910501c1c6a161401c0914038d4330f74dc1b10380cbeb8f6840c81b73d38a52f2d124c00f,d 0x5ee6a1e33180366aa75a8144bcf14e0c43e740409,d 0x1d0044aa230187e9c250b0d06a11d604464e231841ae694ea4536772d1258a05,d 0x95cde1f64870b1127781c02311682c0f30000391c013702c5216141b8ce1f2f1b0d845120191c018d3fb66132587c103216894461d0a05de25b3f84cfd3a068f03fb41404b1c103100c3c0e2002890a1188457818800740408,d 0x20f4a333c2766a9844a23bac902d034f0c5a00d,d 0x1740b1484649071848e031c0b622055eac5db0a1a487d11a095e25b82a5867034f0c5a009,d 0x100800d45903b796bb51015c24d12707857800db4828551382134360a1549a2964059f43b08c3c843204bb22e9a311fb83d1235a0e001000c44ca103080241f5e8b0214a0bd3bc8150202316131713c5c43c081167b10f380846e93a2cd80f1e0778425098984e141d96892011fdf8361a3103da008,d 0x1a294438ec100a29a061910860320e6508f8f3e82bb229149b0281f8086960a45fafd9ee2331600f3ba7074941b17a5022100b2943498738a838b84c0b86806cd870384a0a049ca351e81c29f68de00206f14a88707214804be9f190706a3d160a02e132c8b41a440fafc361b0d0b5ac0c32c902d034f0c473f2]
def ordinary1 : List Nat := [d 0x7bc16110b60a70961a078100b81c24ca0b889807c15bc09007148a459e50380477132f878fa45b7c203297141258a01,d 0x12382172091a058382d1a0e36c0485e3c4a1d0a91e462d258f266871a7dc821d160503ec62d87ea28b3ea78061d23ba67008,d 0x353661ff002f30a6c1c5b1ec44dc330e06cfc990703cb40b4f0c5a008,d 0x2811f9c4a2000e0c06df8283f82659cada8181531030b24a02a0c33a814c2414150d0a60a8a0309b7c27060eac61467c75e6941f7b8aa230e894062a0a074111403896f83f308941c78560cc22cf0e86c10fe06856d62c118ed8c1a069a83d053712a560b860ec94117d0683c3b098f47a2fd105408090415cf22509cb41a573106cd60c313f9dc5703269302e11060d6024a045ca17bb1362434055dcc2250e8727a1d293884d2c672908e3c081e05c3a0b050241d1f098be6c56ce80a4403121a29c370746a79f1a4cbe201d818bc25128fc0a250da2c2c224e120b8086c9b0d82f2a87458168282c2fb70e8376e1d0a075dadc5c1788ef31326509f2,d 0x1808390a241a840a84414e5824e50b9581859008d01a5b9692837bd051f802447a828918d1e1883a7c16f929e2d150d06e1872154372641064c8171995029034f0c47340,d 0x2a80a8cc1c41018a852680f0948014b5b784c63f2010644206d523c1d480f1421f01c36f810a505d049d6a0512f3c0c72c0e370c280040e,d 0x106ca6465e2b4c8261125828ec96149907c62389147473041abcc4aaf8c82cdc05a5414a43e0ac602207958be5231438829113036146915b908747e71258a03,d 0xc8b4c165301c26100b81e601ba7847f208250395ac004144701dbd85ca0031984f04523e304b3fa13b842e23788c32a749586c87586486cd63d107603e32142b42e14328a4113ba3059001c09a5808a20a04dad622241c74d6ce558db3b040587664d195484113aeb4040e,d 0x14092c141c083cd5e120b0608c01a702c782d2887c24e5088a4c2733b1483e183d1f802dcce094073403940c8321c0788b1d2883496290cdc4441229096120821163f64a02868243314c34100803f60b8194c39c14f380c1842f9019d41a320e1b2dc4506a54de1a3c2b0b2260b1e36d078486c361c2c0d42cf50c26e0940,d 0x43c1b290210a637e4b0ca1f4801f59fa6505c2e201c226d89f181ac56b91c020eb5a061d6b4b54a84bf223068f03c06050c432d23f8d6a41d07830063609094f010088b82043228445aa30630428e5050a03275324069e4a670d0389b0532c2465231401c25091904a0325608a415668504c99148614122,d 0x227bd0c06219033ac75c2314f8b6940e1167e091811c377d0c814ae071f05c29aa963e83551bff9df60e,d 0xa050a479b9d43ee30004822260807f023e918b40c772d124c00c,d 0x4700ea4a84973f3544354369e88192631e8ac60002f08e9417338ccb8dd7abb41a3527840300203115a66e0899c7814070c864ac218a52617120cccfd4290184cba069a879894a91f48104aafc4bb00d04c0a1a0b394157d4a0b4d01f308640a12cbc41541f165bf92aa0d86330093a014140e461180a130c960102f3d029b2330f0dad8d964630242a029409ba4180a5e636268715816a5050d864138700089032dc4878db0ad224750941c8076e02c42e8,d 0x1741442a362c5ee342859600223a16028e0ef213483e205a90850c11b354309b390aca238180ac245658c2c28102184c2cc82b109fe11348ec0e46dc4902d034f0c5a00f,d 0x1fe030a251a11445823f21c05d25173826c340e8b0d5991f8d0e21583184e67a1406402130c8401ecb3282a7426530cc2e07479440473062ccad951f7cc1073069c020b535c2c56013a078146b1900430b1142b01fe813b9de02314000f428142b09a06710985c0605144060812a7c601b099446667aa05cb082081a83ecf532977e6c132cc4622051a82b182c01d4642210483f5908084161c21088661a13299c4eb218b8741d098143608288c81a7365805fa5101a3cd7fba1d7c244519824143b0503882b8529e031d951b65a41f06f306835098d43cd1499862c65032382e9503eb0ca460a23e6c6116020f40907061ec55103b08e610a0b6191c0e2000401048c9c4267110f343e76aa442050a0ad70ef15a252c33600a290a71fc04343a5485e09c3,d 0x104830ca170e9480ef4400c81a700323044a909817213d1334d920a57114742324018c2b0f287434671606136231fc70244d110d9155b10bf45eb0589086bd418018f5e30f9628c2f8e41c2f6f3e51c1cbd070c10093148609a1f023cc207a0204b0c1c0a1546a121f0402e4e401bc42231188842466885c466a1d05c2452144b80e9e5f094e01b1a950040a,d 0x118804d38f2b04c25291f3e47b0c0c2140e011409054043609824100c7cce1e61583a0d450e86c201c151b8c81909970326c091fc4667030bc3f54150a83e38012081a5128812b60a4fc7c381d6e81037b5069347c110221c5ee061880dc23210ec1f29159a8580807bd0d8e89b810d494098f1f8193085c2604571fc1c2e14a602651008283830148447c12080485c2e0c02c022e0c8145e7a0b1a030320ea8c5e790507034337adea282b0a9498e0a2104c38f3630a0101c0e06dc974580e1b40907268c2234b0292cea05c0d3c03148a868250da6e09ae,d 0x688f21f9a40e120eaad0c772d124c00a,d 0x10101c1c43038fc0e51238c152801280b2a27180d00696130344e2e14c241050cc034d4040a0ec4e243482c24100999e6ab92412c07e97d094208b0812e4e78e7dc5d601119c096e80f839ee125494bfe4312a3708b30928592222e34cf420131204c100f9cc285509318b0320e158646fec2c02401ac9223a513194d8c0a65828878a169641216291ae2062138306c765b93c1e2406ef01a6a9384028411105c1b2d092c8163e15835ac6c330903c010695840203a1bc1abc098f44c1613c0886672881ef0420db2f782d0203860061203882303702c0e70a909c9a2403028460e330347e62334d8c264590fc0e3e3a08041c1a3249e84ae48303aff1b1d6281727c3792000d8308e2bd29881e03f48385c2267a980a17d11440e150a060583406488446c53294c61f0b3237c97069600ff6030274a1614058381a13061e028000480272b48381e24219b49a1700a29e82a160204a1e360274a161405ae39f3e816a806152cce8e5e6b082a9940035ac233a894d234c58bc025b1082c3c148e5e43c503700405a70b8b4153092da002f7788a02e890646cce0004875c65721da5740c01d584e35a200920220b84c31f90a068f0bc92998348838053a83b0d8d4a9ae,d 0x1f62dac9a83204cc2202c29014110fff4a242e48f4feba0d9045e6933988641311021b2ae0c0ed279730b1051841e87c6b2f2d1258a00,d 0x462735239aee4b0358825200221cc60a4b4aced604f0c5a009,d 0x83ce61b190709d3701844241f52160d41fa082f5029e20d87b3a2a06856b62d91eb24403093647d4f0c5a00e,d 0x207820546c256b8483efe098142ec60b49dd8d62901ac6184486a134310d1428ff0b1140e110b636e21805d2c52011e86436580422427191485c10e301170325f6a81134050eb74791811790046b1b0561e09bca4c0c260c0bf094a0e14c5c29269716412009b8021d3109aeefd0d0489a22f5104d6125085a66921aa25c28e0332c408c2227010d4cc1e870254d95c3c19cb038c72c28001066f03b44d4827aa703589099116a10108497caab3acf62012b9fc221320821120d25879ba364f8c0f420003245e290f9402a13400083c610898c863db587020526c070c8570f8a1263ed3c237c950f950040f,d 0x265041442a0e380ac1ad2090110e1d8c07536670a967f5a814c341865058cc6c0d39aa0b81808034d60601000744f332d84e2713ec0ce061c1c26a790b01a7e362f1bdd2911b088b84d3205c1a57a28e1321225170321f4b048e4ea05be03ad10cba6700c,d 0x40fda166cc264b2c88a7ed4cc0600c3f0295d9a5026e904806bff9df60e,d 0x10b0d07fd429044955e0bf61603211b8c041e268a40ccb0dbc0b77014814276b03998001411084167f391c850143209407f0490b12a270a0a40a131a420040e,d 0x834186b0f91e86231daf948251072c02ee27028308e41274d83d083212b2f2d124c00d,d 0xaa0d61f0f88c2ee63756f1e58150d30c4208b5f72dd881b80c534704591be4bcf124004381960fa08878fd40,d 0x38a0885466f1224f45e901180cc62a1a0f1ea0d581f8325fc036cbf651512a260a5b8f402231dab81a7284fcc345b6c2c8381cec8a4842f1e1d014155de6c36b108934162a61842fc011a14c1cd23e04ca32da7bfe3c092350cce590384a958c3184a041c22870c6260804c7a170f85d48791e8f5d4203821c166e634514616403cfbe0a290f104293b04c5a0b2681c8cc03316084130e0f40c382104c84584d8285e1e020409606352cc9e631a35a6dcb0c1081b16149f16a121087a5c0d19041fe141489828183197827f90f85846441a91ce4180b084aa089184408902f86338433fa248b990d3b41026020ac342007095b41d2b12082030f8640a0d37190aa088c8681c9a16819b470030c1ca7402871140125863203e031c00d2951860e81d124fc70560c3085e1b523c8241a6e8f15221ce2db0e120d823acd3269eb75a239821622d2689c6a1b3749d166c7b8c28a42168d814180101024210598433c4432e9cdae2701d8e1e0d0049c55c6088401306f5071092994c15232809cae1424804006f588958e2b3805002341004cb2061a9fe09c5,d 0x40fda4a0110e95099a0f435030fc0a12814c61b00370d474200734cd97956a0856b5378a4e8005b0b4c68f1a15c67e726e904806bff9d69ca,d 0x40e9f18064f2161507a6e1e9ba88bca412ae8240f001887632488ed065f118d036f67e00cc4182880ce603af15446b9072c46428c24745e4a02ee564033798ccd6e338eaae3b443a06e05098d21140,d 0x2e8289ccaed3293303e7333020c8f2040a0844602eebf2146e8f04c2c01bfc20c89b005c6c402035b432068d7de724c021c463081982caf3381a48bda47487322,d 0x18c0601c183614cb012139d8105304310ce1098954060e6532820d3091a1366f6f06826f72fa0c2267f3120020d060e84c044a0f82e427b88d76280c02422160e84834173c0881a430b400e4280b4c46cfe33074741c491597202c5064d2cb089a440991f0e8be12609a008870c02c10441682c2823350b0f8119816002af0a08ce9732b03486121d056200c3282c1e0c4103448fa2789c221114aba11094735c3a1408f9868160f17064830fb5c89d30f09d63680710c3c243c6d85691055b0394f461a83e760600a5411090b88300c4938805c0a6b4040b,d 0x14094400127a0801918350780e7d9da8468083d2b85a82f70f80c310a174fee2130b80c0a42848ce1e1604c6c1307105223e23951aaba0b9a416171701ad22109344527292a6170e00404dc4430f87c548fe38aca23804114746a0f84d7e2b0a848581400abc402d16080265c1e0443e350a089faf00e77c6a201c080ec7213b842e53155dde42029a38cc422c1143297141258a03,d 0xa050b1100e0163c7c9b10289714124c00a,d 0x107a50366f0c9e4461b0c53c461154f6c523a2d84882772d124c00b,d 0xf79481b060d81013193088411333b8ecd92abb04fa619ee469ba3702c429714124c00d,d 0x41e9499e18387a369a4163e0b9c82455100b8682b17c902d034f0c5a008,d 0x1019c028baa73e00a2d0500a6aba210016a2f0d845901167a980a1bb9b117188328af7b57a429c653d0da6e0922,d 0x10683166761416cbe560e23c957b270185e651a2256a0909a6c2e134003884111313daf91091fce834129b08614f885c87052d86248bda474873c5]
def ordinary2 : List Nat := [d 0x4249f181340890329fc5a3528030e6031014c1042128ec340a2c24c50832e0983a16148a717292f0d43229090844236000252692df045ac8e1d0f6b473ba82bae5a05be01456093a5bff2,d 0x1011cd6ac90a56465062e0f80dea0a9bf90d8092b0ce5135988300702252da29549284c55090a8540109ae42c3b0524a524b041b0b69c11154b61bd7804ea3e1d05c373b240406c2d05914cc9fc3a306adb1985c24a0c90f80c352ecd0b01817978241a3c01caef851a3ad2620dd24040f,d 0x1018a0e614110516a2720e527e6b37880602a30fe00809018442131dc95440243199adc671d55c76ef7a3a6700f,d 0x50d25108d82646289886416140ecb8b513904e21828fd040581a5f01a3552cc43fc2a1088a0534704590080d8781cec601148cedf44a37664d19576a6532971f60c,d 0x1409ac48670018b566613e348ca103b10282be8038b72406f3d142a156a58d0a9f0482261c6062e6c4070612cc10200c22100e158a62a148140641298282636d88045a259f0586a6867a994c17e8bf0b61060811ef0a298489a64318355a1f0084c3297141258a06,d 0x5023f388c0342f3886c1203151a594171a8abe8aa1f12c8a0a0b0191c0a0e1291a46c71b43401cb2200619b389df608,d 0x2812880c8e80498048c4a64898863f1582008036906074040480c221098ee5641b18b6834896d2bae80f060cc3c28850389ead213852b2f2d124c00e,d 0x10100424b0210fd3f0603b04d01221829264884840946325828502c1310c3e232125abe031933824333103ce65ed9228221f7e8e0183a08ef42222130f83cea0392c142f0d8584bb6aa1542f130c0bc300e2d8a57caf12882c21163429aa290db90099e17a8e482897030d659c325030830dfd490411a05cbe9f19034ad4f580246438069a8782a039d882131d904940a928404a0e180608411581e932f11303a041e090384b0e538342a339f809ea205e0c18832380ac1a950535863894702a93c5,d 0x28101e503c4afa14a24010e1b88e1b6c955cc15938941c5b4e1f87a1e10a5c5040400b8388d050ca7a1b4dc10040c,d 0xaa12907069abfa247e3bd14170a6688e62269541a0c8c1c3f074099b45469ca9d0687c1585464427fc30da13400f7421f6e7e03297141258a01,d 0xbdc1a249ea7c343e6311440382c04cce061c2d82811bb9f3265bbc974b40b7c154207ca1844c60b0710938e3210ca7a1b4dc10040c,d 0xc547e61041081819b32ad0c772d124c00e,d 0x10101c1c430385852360683237e0069e1ba591a044443e938eeb6340e8989e781dd84401e4096c0223ae005d05001934564a110369e0e1c0001887058f054071402216457185894457b6e840be27840c61f098ac2897460687c11308983b14444f6cf042f12c040f,d 0x7bca48940562421a91eee7cc9c98429714124c00e,d 0x2a84a7d084580c970c6253481c3823729095e23630945a0ab60006428510584401394b8b40c96858862d0863c38233e050281b4b1e42d034f0c5a00b,d 0x3450e0c222360992cc2f1d88784e0ed092df3571da20e20c43e74040a,d 0xeac621b7f6cc104614964784bac069901610159a9231f1cd880e78030a9ba00038f027a786d388e0391040ac159a875b42f9ad3268038447c6305058fc101b2384a130b0dab8280a1904a031386f2c880a83634318c8c42425670a95e2312b5a0c0466f0056852c5c0f21c065c08620106bc541f0db4cd406d7a191e150986e3e6e08965b00734441766412fec4cb206b4db369b495584313086f6ef830a406bc43984cc4be1c0c84a1c2b0a0501c13844521b0d1f8040a,d 0x174004d43cca99c081387f0405e1140485008008d42829038a09413aa05c0c530471c36c3be4180edc05904681219852053114804ac0d690d822cf530843e31d386cb679051f83b2e1412416218086b3bae,d 0x62bb309aad0c772d124c008,d 0x201090cd6515d5d8e7405038f82e4b14a342e120e8386081078325a1657198201c30a7f0e7009b091c06013d7284147801a9ae8a0fc0227178add8c707198e0b60a0a178250b1ef08068a034499f5d02e73c3,d 0x8048a6f10057212c32829970105d98e4db031c0560e0c2c506fcba878523314928548d3b22c8a3b565c0354b86248782a32971f60b,d 0x41f425321d262920838300eb99596242088989ed71d16ce2772d124c00c,d 0x688b6091fc388e3fe890c772d124c008,d 0x148b743e06138206a163532349800a84d1a0a071bc150b23e6886c90d859840e28824681b4e054240885e183e3100844680d17c201a003a81c6226bc226b8211109e05a40814858a4c187320d7030b4147e4308c10132c87410bc18654404237194680a226f4ae071b804381c168780e4bb686866560407c2c8f35d3348150480b4e121d6909aa52832c7a010a0d9177d09e7838419284208250e924162b180502eba2c318602a030252c062287c2e25659d402b62133897f2,d 0x21e0d948108501a08ce061d10484f009954108c09cdc401612a7f0e706d8cc4dee15bc0370b0f9fa74117d0748a2403120b8080b0a1260a2b034e2101d05e7008,d 0x1740b29cf83f80018425c62030322953176460f8c45a202c261703611084dd054b01caf034f0c5a009,d 0x5501519cadf8190b4ad360a178d92cb20b88c2e232b070dc121ee24103d7b6e840be0818ac2772d1258a01,d 0x20f4a3300cebe20e8be23bac902d034f0c5a008,d 0x204ed2cc2e080407c3e06122fefc29c10ed6018380ae10133285c4c27fa1483eca080bc3a939fe60068c578b89e2e2191c24a0e60ac245d9a15aba0725af88aaa0a089f0042c81ce0170dafc28812f12c0409,d 0x21e3b1153e1a50f68524211ae464320a134520510245ba1e0b9140d6c0400bf40a190704c131b0215c560915c2e34cf80cc8281e554dc071a81ea5ac098d8101b038b03ae34d8ec461b670808dc6397a251bb3268caa321f97169ca,d 0x6a733410ab364dc6dc90c772d124c00d,d 0x3450e21454650ec58404207108de0a16ac070110d73c2c35c08133c9a7cd5c7688d2a1f3b40,d 0xf7844242188070280a0a04a2779165e8801406530e746a74e2772d124c00c,d 0x40646c63f8cd46758eb843c7a184a43113481f25238adf6a010e8e825c6397a251bb3268c7c2309171f608,d 0x34542929dee30018c4c4f6b87c24a0c95f8529714124c008,d 0x5026b29e992a3503decb63a548643a232c7fa2e3037004444d0f108102d3e41cc8bf21d0c429714124c00f,d 0x7410a113bcc43019a002401111d130e746a74e2772d101013d0dc003bca,d 0x41e940d8ec30320a436c8170e0c00e1a268a7723e079102600090840a7aa60083c272b026e22a1313cf00a2798c4c6c17904272f2d124c00c,d 0x3155259c86160c8a664118f1200e1af685c22781481c272f2d124c008,d 0x132a2b04466a87f8c0d4a330b83e6dcf824410e05960382d8347e470804a8e3b81a7bf8250dc003bca]
def ordinary3 : List Nat := [d 0x1d024d1a081bdc90c772d124c00c,d 0x62b1a9191c0c353fe890c772d124c00b,d 0x1f62d87013230c6bc812b8e82ff74e908ee5a202027a1b80074040e,d 0x1c51791814008c41a4dcc87112ed0e8b1481b5cb2e2ed54eb502897cc09424144b1248e2be5820fc16330325a0905010a0250808820d71081c281f7492c040d,d 0x1f60495a0716875e462181722c5c0ca61ce61041296071274902d034f0c5a009,d 0x91d140b69874ce363d4683a3a3b1209a290371d82688871825374eb519c75e7124c00c,d 0xbdcd43c99a1c88280ce5e0a8f1c16c3f51459f53da543e74040b,d 0xa04d61ae784876181386c5e3c549a60e121004c5412089d32a320a3002ef6dd1d8d81d099e588d44a8ccc4bda474873ca,d 0x265ec811443f9585c369c5884cf5a31d094477526d1c77034f0c47322,d 0x5d02c0a2547e072104a7a182b8855c7a8917826c22bc1434500a481465219a1f3c7d4f0c5a00f,d 0xc15a4013f004383231ab04cb23a029fd7b0506c5a940d9bc301c0dafc421e39b64429f389d8e30b030c00c6f1d99cb20112880507c0e85c2c18385542e323d814101cae87c0cda04ac012b00d4685a163a02c435d099581c4b098782c9509107a01d0a8cd7e210384d84100692c8e5f11dd4306c060d81a3f95814285514083680c1b0347f2b03859596d080c44bea5e9f88e14128a21c4a17b44560e9b8967322,d 0x7f8fe190276a5c1004c1a6b15ba0244106b49ca22198a8dcc022640f012021ac09d133020f81b5d8ed1e9c0d84c10b504ab9b8671f81612d50f838b7020a2ec304e26d1c77034f0c47322,d 0x41f54338d8a5000095c42115685ddc20e39541a35150c82897141258a00,d 0x87c2e1311080dc349481a9e3d0fdf4ca62378a0be5885088420b0c88ac21c3d38886012fabcf8142a92c145b0c14c2633438765c2820200623702adc7e1b0d1f8040f,d 0x8047e710ae1c503f1b3552411088b414f02d9fc267e0841c0c2d3f0586c16ba6fc14161424c7ccd0989d6922,d 0x7143438098582d2c87c40143486065061f0ad183b038a42245052ec402712958a58309aac02997cd5c1c02198bcf3c7db95e7892160bc221e0b1d8143a588802c2304030de120f08468080dac412031128d06ff1d4104a1b4dc10040a,d 0x2e8009a82a36010185eaa278402e255206ed001aae47dcaa093fc5c4f1710cfe112306d1e51d5a50563f08ac844760d46034ea051f42760ae8345c985c0b85c2ef682d9e2e530b85c07170b85ce011084dc79051f83b2e1412417010d674040c,d 0x201dae7251496d47c46232209808620dc5062220314d5ddb44858f21828ba1a31b0692c15e3238a867dc1c0310e0a8a110344d059d73c6c0eb746c56e81340f175204cd2138d874be920e0e0222d1a068267811028b10a3785c107acc3525c2109120a6080b0484a8b130682d6e1e06062632681c465b030c010d8058607774fd9f02274290682c320486c669914b6c36027a86a6027088112012b50c9220a3617e4604b584792130b06df5bd0d059ca18061ac3f090442c342f090f88e0714376a2420e0543a81094001c18428d0ec02fd0489a063e128ce90098385c29268d0662b12b906cce1e82b1c1a0b1b90eb2098fc681b2b0c8395c0a05cae2b389a8b2272b0261253986b3241f2689c23ac47a7c601314010c4101f0dcd012268bc3aed0b110a0537085cae2b5c07c0c6a030c3223d20a141a3009a994c0a16af0148c0b84451b487058486308198242c73080707e9432e601a0e81032c08405c3a1728090ce0401eadec0d810349fbca730c461b2281c241c0b10e683130958904120088f4000610970e05786c230714994562f0f0d80053098a02ccc15048e43b022cd1420b09c0eda639524be9c57c00240d6b0a0280eb14710f19281903445f98748e2cd7031202616026e2172181daf231d106103106948111109038de145baf41c09168281819168291e5714080201e280949e2f0228863dc210945a879e92909ca,d 0x107854b2dc291b4406356aad0c772d124c008,d 0x2032fa289629da99d2162f5849dc568c87c46085719414160c8a364380ed500c6e8784c39225b8f8102814070354b7e1424a803507d32122cb96e620088f542019604158170ba4835ea21e55e8ba0a078cc23018afd466118d031021d250b2ae072440e0ced879ff4a290b80e2e130b40b8c4f870b15f1a848ea0a5789c061b0e85c7eac198a040466c4309b02561485c07170981a2e24028d20b0b94c28060a9aa0f86010784eb61c000242a32dd8fc013a005721d0887c50240386b763b3f880b0ee1aa003a51038112801338f056424ebc81c422108c1ab004ab80c2431b3c5c076bd983651018b046144c039c4260807930b84c0987e102281daef90e848340d3c3a97a0e3c378764333c60641686960464515860487908b04a8063c1fdbfca,d 0x101960543645a0fe3c9879ac86769f0080c5329871ce0a428607a0717838c8011309ace560805d9a1d8b0d93e08f485b6e480d068f010228b234571ae05529d00350ae210585e683a9d3c840d9089742216da0955862188cc5093321552221152243a270a0a48a012b1a9201f0749af5c10107e34133a0866e160e04c4a236c570e613162c070bf100bfbe969a1a4160dea10cde6ccb0488a251807c2636a905067694ef14b11369e885b5cda04495ee1dcac22467284026dd3c8e06428be83520131a834d4156426c54342817cb007148110e340da4c146c1dd584c045117fa0da5a835361763571422b252a638fc1f07d1a36040402218659d801614c9046219114ac366a9909836f81685828111fc14147f0dbfbea3d174314c1e0b80418001d0b00633569e415730832034140d010a89c074dc101a009480211338f2639a5908db66905881335a13075a4baca0d4b608ce0704a75c204c3c9b5c85075ae8c874a0260d045ae2f0873c1a35192ef447523650061b28190b2053a87d6e1167d2e542627a0cfce8,d 0x4024537c4bd6527c02bc62a150d8264bb48fb4e4f5673c101c2de6a127222809eabc0a0d916451dab0b2225be842f43a6890523571850e35c0fd40040c,d 0x1020c478a91d240517709505642621c4b981f7745cdc074db1038f1842f41c0219a08e4ea248041a00311e08a4b038518a02,d 0x6884820a0daa565cde530e746a74e2772d124c00a,d 0x48e5636328202f49814140104b0c5c48176340c520a284365b3c828fcbda4749a00c,d 0x3158d0b73c1817987e809124345b2f2d124c00c,d 0xc0698d2ad8b474160cdc91e382d972140e920583d034f0c5a009,d 0xd104e410e8e8c674652ad0c772d124c008,d 0x20d7f46818590999dea1dade4ce223ac828fcbda4749a008,d 0x231288b0262c0da307e082f800e33e0417d22322feb89e1075e18be5f6f0685c41187d85893022509c23350110b3006cb4064a5f904251b11d3c641c0101026677a0349eff750605e1f2b035d8113a09d70a610807201c4d0a4b2ad6316c0e113184c663add934b4124f0c47340,d 0x68a1c184440f176aa75a8144bcf14e0c43e740408,d 0x28142da8a512168a8dc18010d862191a81c401b3d310901f1a84190772d1258a00,d 0x404650421411af021643cea1395a8c38102dc7a8b0d1289b372809c4e645219c782b69081b2113a060e199a7d780e015d2b8d0d53083c8eb9841f16e4f0b6340cf71a0384a7c7d07425415904c545564ba164232f9200fac050083da82080c3ebfc138490072595972425d05850c95c824a16a193dd30380c0f44ee75c2617188dc8f821bf050bdf3575724a8e472d124d60407a40ca18188a95a1e2805c9c20088518a01,d 0x2314a0f8460823644248f068b85c7c0d963800a918493017099a11e000b4345a4726d1c77034f0c5a00b,d 0x101194adcbfe368481620e99fa0e22aabc711cf3553ad40a25ce02c0c1a800620e80e06f851803702008850c00a,d 0x804e893ac2a9077ef9a68541210245a830499c4e04a029280a0a4718935b62f83724b209a701c6a1b47c2411158be9a12a187c6a3d2ca94ec962e0942628a4248e60d268f8564364c0350640c81488061796468250dc003b40,d 0xc55482037845ae694e8e01a772d124c00a,d 0x107a505a68d07e852061c5646a207205240a322d4449034f0c5a00c,d 0x4ca8a29448dc9500bc824d30b1a6d62f349f02e89000682e205aaf82256b70281e5809985ee761e06e820a0d858420d2929952790d449b021b6869d40b4f0c5a00d,d 0xa5474123387c36131608d8e1213844cd2e11b1e0b941a898c83e0d94914934684fee0a3839840711689575758e0d82c06241542229312a82278fd8586c16ba1e01075f8248586d11848b83e950d026270a0a40a1318c200408]
def ordinary4 : List Nat := [d 0x1d0444304d3d4745e610d80878011414dc2720b8808b2f2d124c008,d 0x756941508c5ac30710bea320101dfc3209bf40436555e2c62e3e13c9f1d289442a1a508b44436f98c9e00e2bbf0ce0629870900a2c03479991b35bfc38199959525291942f742a8406c2306288509395098f41d2b0ec26657a9e890291d3c4b72701abc28171309c283b2d0941e24cf88c4a2a3407e73ae,d 0x11c1ac101e1f03ad41c360080d63aa971ad0fd7e62742bd90e0265cd206a586cd59a83c3b1d8ec2e1d292cc146a0f4fc4c230a0386426218c9225c11ddc650f128770a69113aae21813060a28514074d406193903a8b2b1b0280e0c42c3c0a142dc2e037a86a7feb0679830c27b9a6561b1389c303171bc06a13158943a1415053b606730bf2a2c01e7022202b0bc8267f783488174780a0ac20e1101a4d0f01861111a6012b761600c5a0b0d8786cbb158804a155f036377c008a0328203104d8ca812f0487b6c0521c4a17810560cea1bc1c704e054122210b04b20043b0c04790d075fc03250502db7861b80e540b840f8171017a73c5,d 0x1ef158c60b448c02e221f44034145d87c48051a844c4ca082d55dbc0d900214a1a98860061c3109021409081e47388c8a0630c8cdd416310b89a2e138b8a68d4eae02064070fc30772d1258a00,d 0x741110391c0c35c0a8440772d124c00c,d 0x9707e11f28faf4184a9bc0e01deb08344b1b049061a310608a890004c06af2807036b6218589e4f1e9fcce1523c42980e7b850206e100416a320d4fc70b9010042608a91f02d0d2b81caa0df301e25aa6687c3a8a8575e3892456285606d4b3d4c212a005b84e0f0f0e83606948b67a3a080cc120b8984e141dcd0109a20cf41e24cf88c2287bc2257ee40c4003b22,d 0x1d07003a3a0187c061f170191a31d3dd45297141258a03,d 0x1008fce36c24134161f718c2b6a9108b01070238608474091ebee0a29822d42f090c4f21c1287174991b048b8b2098e8280118aa6b0231a8a80e780b894267e9d03478065886c904d2bba816723a990e017cb2211e3f2289df60f,d 0x140c1895334918ce82770aad0c772d124c009,d 0x1d024d1a0a09aad0c772d124c00c,d 0xc563457b32ad0c772d124c00a,d 0x62b342519c3c0722065a612118440244310f43e14a5828b00e188989ed74c0b852f5579f056150edc0420b59ae84611598325a6c17698200f94261ceb84c2e1302e1a098863f28944a294159081851aa010d6040e81132063781c086b021c53832c5040118ada0314c071733c5c2e038b820d719cfc5e5d2d1258a05,d 0x2a84a4cc0e3e09b091c1f091043a2c100c838131f8d37c9714124c00a,d 0x83c8e2a1f815faf045ab83c9d002d8245979bcc4219b9218ee5a2057cbc1d23ba5bfc5,d 0x9882b8747a31dc42040b4a0d9c9bc648bda4749a00a,d 0x225bea29268d21045ae3ad1648c2080e0683a6f4e35884086a15c5a18c80f80c72396302c50241fdda163f8aa8c163aa100408,d 0x1018c478186491052670a2b8b245198bc258a03116b40e12c123a30e01c562d2328d0f4380d8b869357030ec4b20b3112a581a0d424236316d0489754908a2403122b19677950040f,d 0x3de79166b62100fe40e1361239ead91f0816e35fcdbce89714124c00e,d 0x3d5c394810aecc9b80e9b62350245d2d124c009,d 0x20f398ecd8266f069c09103f703a160b10fc851350b01aa24606ed59626b4c260da78348811074a55212129e068030e874bce221a093bb40d0985ca61701c5c102186d2b2f2d1258a02,d 0x3ec07539062122818040725828869c170d0669b62350245d2d124c00c,d 0x4c5363a9707c4b16c6c8d7c1a8e9297b8d06d0ab5138216a3b051343e136123904410e9ac3e20090e840143c850361d0a678dc641aac19c75e7124c00f,d 0x1808382b870c1c1b61b16b24261c0e258ab6f0883ac416b6b61162e14814eaaa23170c7604f0c5a008,d 0x2f7350f1980675e0640f9ab8ed11a543e74040a,d 0x81d3e38658d8270f2b87c2e11c98bd3611b58488a010e1239e083a8cc3c74058ccce1e3c8d4406f0f85c266918864821d28c58150611834840caa2e9d8110a8781b1b0c0048413a60083e08341846a0739380e245058f8f00a0c2543a750c1c09697141258a01,d 0x8c458130b10c26110c36c3071006ec202fb8c7134552b984404a110900e5013284fa1e9f05ad782080bc341a68864664730e884c9a0710435bd3315c281b2b048ca07145482716311367c0d733aeb00776094e02546070381b061cc500eb5090fe131a3dcea274c8d8fe133c92274182809420a9568f515760c8cac23bee1403858038110e2119ab0865743835c5b703ad83433069b816c0088ac1e440cb2062620e90c360855044221e0e158d41f0b8b4746607c6c467a098cc96337ab4c84aa0997d18991b10e641d0a0cc364a1486038d3dd904340d21a0c5e17038fc44cdad0901c4f56134661a26864aff61b0009a122aead60101509c1155328d8ea760805c1a001d010274e0d840a42c0e08c3835209bc0e1c2994c22c82994c3817132a4506a020b58590b5d84603237b60206e168d43e7309004191e388e018192080c22633183d60420920953fb089a417fb648b89e2e21810d608008080ce773b9eca120f84822350a0d42610098cc0235097e4507c0f0b7a94e0d8a096f30717c3858e0028501979838be2f098b80c0a29cd02e1be387a5c1259070381761231320a17849e5e20eae43b192215c02577ab244a0e18b348a111d0d48d621a8503e133988036cc031d860611ad18d4061380d5a1f09208c634100402234102d45ede0d09b50103187ea2240a050b40b7c028b162bf3a5bfae,d 0xf558c180810820186c8a49a06bd1c44f0f28802ba1914814148505ac9fa74028a87c113408416061856c433e118d22e8e3fe88e6f20c85f6b63a70816a144bcf1249467862b26a96858c6f26702038005fb74f24451a1402991485030161f0d4286998f110e3a5485e09c5,d 0x41a0c39a904aa40dae40447088c8399009b091c061856e66050928120b00e84c6947e71258a01,d 0x7bcf8478685a610c1c7828c2c41ffeafdd6890c772d124c00d,d 0xa050b6a0e9643c330734d62420899810ae9ab398430258b4cfff6488c36d30e258b63610096b20a17a3ed818bb8d9841000f00142d23c902d034f0c47322,d 0x10d7801c5f0b07c023f0e9411e6b0169c1e002a04c50dd1e2b40f8906ac0621e2f9b8307019217cc0126a61ce2afa84843610a9bc641c3c63de2121017c26200711414156a0ca0c36d81d0580309070c2080e0682c4506990ce2c61c2c47c0038f9ba1f461b37032785302d860e06bd46a1e0445461940310433ae1e0680ca6a48bd4f3623c381a11ae63e1a0ed9c881a518c53a38128808c2c6187478a134acc1a726984b8428cb39044200717c26150c806002c08805ee0f1e0ac1c32576f89a08218479019100a2b80ee0ab83625141cd7e340b2b9881d7d2e43afa0a134c80da68ebb212008b41679350b0e2253901e76111436823131f0510f350e8204a91ad271c81e03cecec3f0d09834d263984406a598507c4b328282c4433e6a60283a8888ad21988c44129a878107e099b1c212124203a160a07c4c6441a8800319ab04081b24018541ee4095c21b1d87b1e4816034bc0d1f9d4c82500038d433aa07cf8620a0443c7912a38d82509068f0de8e06c10512905c50dd2e060deb01c0c92279378e83aa125077d457280c8381a19834e5b6ec030a8121d82818363c4ec225f06a6c7e270897cf8620c280040d,d 0x40200075b04a5b1f815b41a500e824351b045ae3a7896e4e8b3603e2c29008288a080b43c120809ba0289c475fc10bc0009ac4181a950040b,d 0x80e30300480c951307104305e45078765c2a8582c16ab0f63a9204ab80a0d13860918d0314829ee10a8ce4010e24424cd2b9143f1310b0c4a3b9a022dd9406c38299f5d022a41419a10040c,d 0x7bc10159180ebb608d810252b0487a809491c0c4d49875a35f16800c45f01874403812aa818650f0882e6ac90c82741069e03a11230ec65a5b80184cb70d21a9578386eee23b2419ca251a1064447f7e05c86367607eb00607c4c420b0e15822551a87d1a3413e9838613b1208203178a42824038696ef70b8d70b4a0b8987c1f2a0cbf6351e0ac60143a02c84320a060317c118b992140fabdb9e02181df41c0a044c2252c2ef90ff198e8a23314242824805159d7616f05c7e7a1ea742a1842a74065998e41440c2e010c40c4333886074085c4ca934ac8110b32888a0030803ce01a701096a31158512e28205941a58091102e4a039c80f1d098d1dc250da6e08e8,d 0x9953fd618644fe082f064a43f02c74a5611e82a013ebc8d0beba05898f9dc6a2d450d80b1c648160d858ed604f0c5a00d,d 0x132820a2385f088a80d69848aa1b0d8606254031bc5a86941bc3e57b4b6e15e00b960061fb70b0231e37a8cde791c074ae110f0ec0ec711141c253469a03c121f09926182737834764b4aced604f0c5a00c,d 0x3a0ad8850c033448015773d2ad0c772d124c00f,d 0x4ca58f18ed1401ec0a95f5fba0a03531348883018f5ac778177e8c02c6e660a84417118d4101c2f854280e2f850d83b17820eb580086038281e05c643b25ca86c2009670b08f18098aa41000a036162201814232c06cdc0108080223d0283c788a0b959c628298fd1eca08060451c0a2702c750a06116990e8f21ae67404c0a17a39a46c0e229cc545c8d0bf4f080c8843302989672db01287041597896cf20a3f1d4b40b7c155163f0716c68250da6e09c5,d 0x10f224a48a4a960112105030b819101608f660b9f096b209814d2af000640e040ce1838ce3a0825c21f2cd55e131e6097811158c056e10bdbc2693608d8261c1e81d383d411d068890a190e6088e05e6076230744aba1e861b463130f8bc3d3487dd46f0c22cfc6c12848c825007943e0d2f7c124904e838d44714c142636132650940,d 0xc041c85ad884b831668291c3a04060301c2880018b3041231a0739049436fd30689f020d94e481633058ed604f0c5a00b]
def ordinary5 : List Nat := [d 0x9640e044a14359ff14d9d3e30d82d425230fa5024219f1482e114107df01b04abd7e360d07cb9cbd804d441c104c95e1f3581871a6630d662067b474601f00dd87c680526c2e133e0ac380d39881882f0c8d2ce730d96069fe10160cac30c224107f0babc24863790d48281304d2c5070922184f76baeb57e0f0042c619884942334385c4a200b0d436e43d1b036bf87a3814256e178ec251dcd0107d8707887650089673ae,d 0xa7460e50a190501703a5008473910924a2000484e6b4603c2b1058ac7d0c12cab0f8660d88db00a6f0443e6a162c01a2f1b27c5e4726a6088372a9a8b20d178fc0a803a99c3f0c1f018d2d12f095000c128304a2f12770621919aeaf4fedf304665961928530d255a47cb23845d62fa0d069f8433e0802c7f348b504319fa171a6e0334c34a10b1d21280e82c82e1b2d860b60126ef02e2341f3c441210814282b428d202af882c616ff03efc14830a2800862a38886c6c7b9a83c643685c06c6290959c20178a5200a098d17e1929468f6074f2f84a700d8d4a9c3,d 0x68a850595444184291d5c120221c3b166027034430b10ca2076d0c864700d09dc248148a4c3f4191081873118d4b005378d82801740393427a704294110806d5f2f2d1258a01,d 0x406182281c5a061338c4db215537ed8b0e3997cce2219c2a791f904246e268b83008298bad15231114561a6c01d960a14284665443d44e01e07106260a11338ea27073d89e64418ec3058760487e052901855aae38479a6d091906a33c4801762110a70108f8457c26361405cd3ee1009f1a367f2911eb9190e06a74cb8058e3eccbc0b679050387022070948425a7828d42c0bdf0a03b0c1583a4e4e5a05e80190a142253d04c4a6964088221e921bc31b52106d243f2274c3c27658cc533c3268caabf951d75bc3,d 0xaa120111f9a40e120eaad0c772d124c008,d 0x1019c3ca34228744aba5206d720c41045fa76b423b03207cd5c7688293b84a1b4dc10040b,d 0x8683a6c0c1481051180747c2d34028b1cd349042a1256804ce73b3a88a22dcc8a0acb91f9280a074a82932930c00a30421186c262008911606b04629fe1f479b9021b049f0086f0b3783411083ac00cd22828dc591d1be101193aece2105512c1045058a47412250845609140642d02069209f02230439e1c0693e0446e7834881a2a8805a341184590300314bc3292aa54ca338f3681a58106443a3e0881120f18d0386250c00702c4616e4558360b1c8289c139b4340d2c104241f3f1b4345c492400e47148d82c1d54828ac0c598a0d4152a00d599a1f2b7fc131f8d00f8c132650922,d 0x81da2ed13034782015505770904267180826a680a120883896200a949cc1c6ac05e05b03024fc0ea7ba036224691de67b23e544c64a58077664d1954245c0a6b4040f,d 0x174144024e9b9bc3ee30018c4c100f8e87b5a39a902c4b51c917b480c061e0bc4ddd80408,d 0x522b0118f40c8514907325714ec064250b064c45b1d068341a1484024ca174ca50310a0f82c4f0b0f5463f2881d980618737b22d0325424445aa3ed85b098fc68b07485c18472c060d60296bdc622e082b99e2e5306424084289c3741a623c7f23adb056a2d1e3c826700084d8c9908bf42211aa654320706304120e70a680a13061cc3741a623c7f23ab09c5ed8021af899203230506f219299c1b458382a0d2c089360d6b0ca166f9b9582420da0a5800c5104c7e2a239bc761806242fa7a0711504edf0034f02541d5a266c0a59c1e2406993a6174004c68f7114335b40,d 0x2814286d86500605850b7131bae81d0b0a77808040186c1a67a980a08570a44025e9c311c3a1ea75222102ac0289714124c00d,d 0x11389c62cd2b61c26353d60062199f2242a13340f82e2a0284a081523bf27a581104838610b870f02512984185c87838be41670944a8d2e193a94f25047ca34073b15bfd4489368255605994780744c162849b04a90136050662d05a100408,d 0x7401a17a3c281d2a97810890d23d2c29652ad0c772d1258a05,d 0x91d3e3049a3d120d2c46026760c238320722364566b061a81e81993c648bda4749a00b,d 0x8203e202b07c657c6dfcc3ace140b026331f010c41d23a484a105606c30105606d58192e0626c310c81da2dbb28a43e135f90c28b20dbf9f82d03110864603a8500bf069615e1332bd4241d7285069473d83406ed131984455098662c171e9703046290743a0d248044a700d8d4a922,d 0xf546219033af88689aa3c705b3f9d41cbda4749a008,d 0x1189448e2a88828b1cd34c043a28092c806da04839340a128d716092858d48fc00ca43e1414a1c2c45069902e0d2b9895c65f49dac01e778b036bc4ddd8040b,d 0x9b868cb5d0452c183743240100b0b85c7c094602a45b487040450f95884521a82030320d9784ad54eb5028b91c2fc42344489c22d810874752e5ed32c10e0f10eca0112ce4040f,d 0x103a7e0c18b61486a81018cc26cd1630c2a1bad8281c4b03844a01c451cc9c18042ec32210c0383008eb34c30e51fee378694e8005e18218c827c0050946b2f2d1258a07,d 0x5507307281213511850366c0e858ce1f548287e082817c34a9bd820e0621786452052b0698658630c4c41d12839ed1d293d56c8f0003051840b12e4097141258a01,d 0x203b270856313103bb4258a0ade04e9b844961327e5c0c381419cd0a31c0005017002c4840a41080e80b3c8c82833640a2dba40a2593ce81f4a83dfd4dc100409,d 0x68a161a097d6095d6948e3e03029800108f715c820ebc83f2da010970e01a68966220c16c0e000d9c4223235820587c1603c062653294c61f0b3237c979e29c653d0da6e09ca,d 0x26228849276909084d404cd870cc7811088148e1d0f6b473ba82bae5a05be01456093a6700d,d 0x62bb309aad0c772d124c008,d 0x3d514aa43f1aca04d06291d3c43b2f2d124c00e,d 0x203b27cc355c0c2d4cc0828c8800132c2c6c64a2e304b3281904ce6f30200d8e6f137c422b20c42c5630ff889a2a1380a42b0b2a3d438560e0d4a2732c0051928488a862102188c5a2621804262a0e035f4281900448ed022cd12d20f880701dc189ba832128581f1313a80ac1c460d4106f068543c331682c1c6f03239f8fa0003d284d6081216416587f2a12044f03736018d5046ba88c8df5a268784e6e0a4b835f8a6807183b630a1da12a58684e42111340c100e6161818928404b253ac385615780c8fc3c0d90850dd0317dd68243039a653471103e67030080e04411282e13023e85e1e1006c2254d34a83c1c13934c47e24905e60e9d0fa541efea6e09c3,d 0x1fe030a35818955b105058443ac912873a0cd7e4cc3f160d948148e41077cd075ca64feaffda0026c9188701a271aa3cdd2b0e04ea22416848ae144f0c47322,d 0x7d89a028b6264a5f17ad211586e0d305a9011281b2147c5a471481c6a741a864fff40d87c54061a95c321f3988000121d1a9441c297f64614022cf6344048309ecf592a0e66f108c93212e1189eee88498dee3509035ec6d34a50084750834b0056303996570f835300e7110c0cb517c902d034f060229a1481d42250da6e0940,d 0x4248ab50e010310c87fcc651a0291c061923dcf690e038de760db9240043151c45034f0c5a008,d 0x1408fce215eb1c054061a866cc4b0f99003da1d0b2ea011c5702e7e0841cde66219c8e4280a1904a03198a1260a455e87e780f9feed40,d 0x3452880c44b209857043003844c4453a86082086c407a23a288041a15b80640a1b44ae806090883d66b035ab058231027413092b070acbe98ff40e540a0b40082108701a0f06039302e110b99ee2130b8685c1eac81a900ca88365128cd8316c01146a8dd2e01182327b88c200f018401e0c5995846202b1640c68071cfeac99462c1e09138b85df54782c0e8f0581c1e03678b80e2e67a980a17118b83c36800840e14608654630348246a1c0abc2d81228acca28503f5070183403808460989c70280cbe89e10218b85c06172e05c98070b9707f170b80c271e84cf22a3f9d41cbda474873c3,d 0x4ca084297d5e582e2a6cd1d1850ca01b61844bc7c1b8b501322d914b81a4584c66872f84c3a50870611c2c0daf0224a02950040d,d 0x238071ac644221230df070f84d81010e27d623009394d8570b88015b919ad5c8e50eb24460e0c044cc48030a82ea6052543e1f1d095140a359f8274e009b8f8110fb2410284cc1c544a103a0af2e03950265703844f81056068c40064bccdde9259a40e57e5c443e131e9843235030b4161b724800862a388a069e0721464320c0b48e29490608415099117e2d03214dc23110482e35c59c05444118ed003f618919834101b868250da6e09c5,d 0x43c1b291596d642cc6084dbcbdc00ca0165d50d225b050306f1d043271f285cce4214010cf82d0f1c850e432094702207101011a5209df607,d 0x3de220361e895d861a80309bdbc900500f2ce48320ac5e5d2d124c008,d 0x48e0828b94691a0d1704a20cd834783e5088024eb1d0f6b473ba82bae5a05be01456093a6700f,d 0x3de52094407a732881847cd1998773620480296282687c4b4bcf030527a3a6700f,d 0xc041c8514ab4ca290fc5d71881d1c825200221cc60a4b4aced604f0c5a00d,d 0x8c4a201112841a32c3f05d7703092cca43552d4840d5301d642f158c870765a8616ace08bfe202fd80cc960a6c8e8784d138d4366e2f86c9006051f8eb034f0c5a00d,d 0x7bc130c8392ae331aad0c772d124c00d]
def ordinary6 : List Nat := [d 0x10204c18a23806d876d139d8540d019042234ea3cd9a6d1518497055cde50e211b041b27a0e03636180101a6e7f0506d722504844695a000646c80899402e7a050d86ddd0509454080e06eda059d86422252b7599208231d21461102f81aa21ece86dbe4b9c086010a0627c520f84b1006760640a249fed4a0272b850920112a269340,d 0x281288083f8b09e0022ad3c9200e3e6607c78dbdcac806ff083212b2f2d124c00f,d 0x132820a200069c87c06270ee7c311d16c22f50a0ec24921e45c2a320716c3b20053b142e31798c4c4f6b87c7a1fac17c1a730b12c08596c059bc4d0873d2c07390485a122b8a08067e63a6700f,d 0x424565b09f064221045ae5920b0c1e73117ba28dc11dd41e4019a1caf034f0c5a008,d 0x502510ec6162d20f8aad4382c004523314860161d2a82a6042076fc0222f40f856da060d8444e0413dff3b08979ec1745028a42c7f9740a472387c8e1d844f476284c2e3103a2d869b2330f0a3500d27d5836772d1258a07,d 0xd4e4625730d5128ec08f840772d124c00c,d 0x140a152a5b0087070aa1ac60267cc9c98429714124c008,d 0x3ec292260c0106a8836bf10cfec276496890c772d1258a04,d 0x80c909a0a15436c304030620d21b0c26db1b032841a17875e8072a8216218389b82f17081480c3221498742cba8a410160f08c367a08a70639e3f06c2c83069b4000e4e038627f112df4217401a808520e4003e5c0a6b4040d,d 0x41e6b0f09f822083394478c178a9c6251035861860b05886112f57d982183a9c36b90e8e825aa67a980a17d11cc9a4519cabb812280946b2f2d1258a01,d 0x1a9c8ebc0111ac3be6914dc90c772d124c00d,d 0x101d90ac52730712456190c9fe1f188184042000bcd22037818a48611f24601b649b80e4b0a05036af86120c41d08c406485657901213cde44207a2c005c6235d324682029d187633438784e25f004658faa911cd2651122178370e83969c3,d 0x80ec88a0d88c9c3b1f154942d0b14039bd0e0c286015c8a12829005c008621202891ba100c8a411778a1f82653035362a329048d276b044a82037eaac006bff9df60d,d 0x10101c220e218601d36048218e0529820363b150201847348d01402d488b222f27e34368a058019a2a038c85c53050702e131f87768280b720b0e62282c25be2e00c741609134764f6b93f1a1b4b007223606af8221f0a134f21333158a58309aac02997cd5c1c514280418472b02650001010426e8ab0902c2b9b1f802301903c2a047b8d020089dc6411d1c286c382a098ec9a5865d70761b088a0060eb1a64b81000189c2489f84846760e0e0340a87914fe280c8384a0f1274c440a9e3b6ad090504097070885978131309cae142491c3a081023e93c5,d 0x3ec0d3440cdc1118410ebc0a8436772d124c00e,d 0xd4e66f5660f82e69157eb2e0118819e25b0f8ccc4bda4749a00f,d 0x44f7a358346a1f0b0885a9006800c54c49a3e64080d11c3f0c27ab442610d9f90c232c4fa3e133184c0ba6c22a4f28ec0eaac006bff9df60e,d 0x40232b64184234052c4ec581a80c59fb4315826440600c6acc26c94216828800186b0342c5d710c30c50ba088689f020d8463c52735dd568627078022234018e01110050f21430a70af952a802bc058c8809020231497a8b3603e9a870b08b3eba1a0967340,d 0x502030a0503a830eacd2c5c2ac692a01088c8842d259843602038693056049b07a1054913b86e93a2cfaf8e40ae7a1b4dc100409,d 0x118944e6748982cf200380ad23560d02bb38b1420d2472ee844ce681b4f81e440d26090e01110c15000c5882404480d0363f7f8419031868205f5d920585a122b8a08067e63a6700a,d 0x30107144069311a260d78378289e5b11908de1e054c91413710982e17100485a8004b8c20dd1e3743e2018c944edc13ec0ce87318292d2b3b5803d2333158623722950040e,d 0x806006b0f0a4c31747c2445692291c5050b1a1430b10986cd81d0805c4c646eb056238b1858941bde4480dd80b0f4146e2b7946cdc212e5975e05044261e1585434a02a0185ac65890822d70f8a86810108143a240508a3c1c34c1c3072438640e1402289a479980a115b533918362533f444ca97a0a80e003106c86160e050c45f928bc2c201d870c84a051b01e3c1e8d8367013284222f1008024310320ca064aec78e01712ce4040d,d 0x10794408ec069abc2582f9585a20e091775a21e18ccc12320443e671d55c76ef7a3a6700a,d 0x1ea82e6a821d9b8686f088511e1c4f8bdf832460505385698349c0a2907c2455128742ef68e8557e0604b0cd89a05044bc7c15945e16c5f0d487052d9143297141258a05,d 0x20f3989548f6af46cacd3af368904111aa822d7de088306adc829b23a1e1e2de5e0da5867034f0c5a00e,d 0x8041a484d4fc700a03e2cd9fcaf4ac2e6919b444ca968e096c312f1d01472050446a2a0f0f9900984a3a3100502ccb64b5900c6b1b1a97ef4430b83528553387c2a360888136171004c0b6f098657212151a6e977090747b763a8447e1425028fa05224344b3c280905ec11d09673c5,d 0x10084036ac1fb00de2042948367107939ead580bc0b606049f686c022919dbe8946ecc9a32ab499410de8208271ae6b40409,d 0x40fda398fd260a5b0c08a0133819a42807a04a608240ae77142f8d48e2a1d030665c022502782690b47452119a8003a08ab8fc4a09c743032b7036361c290503e01610a01be8d0afc2c2951ae3fa0c5984c754fa60a033491e07dead6370a48f4601004281f0cd0e6a2965837981f03370fc2f0f17010bf1b17dc6836a834490d1115274050413b96008f848fe1614b003a28d91930b8fbff9df60f,d 0x48e8a851847fe90c070b0934684fee41478541c6a3428e48bda474873f2,d 0x207ed1cd485b4b251428a1aa4c64381197c34363f074501a4eb246a19469e67d2e348d7188e8c04d923d239846ba91a6e414580c01f1cac2682cc626530147a36e150a9a321c0b426152cb241a3c2519d82bf047445a130f0861a280904c0a0a7261152072c96c1c4b0f6aac006bff9df60f,d 0x1ead0cf220140ecdda90f89548134842032ba11845904e2387c8c277085de4226e91c8c2701899ec6d081c0344d17dcc272f2d124c00f,d 0x5028549a3c1a5875871b7bc115dcf99393064529714124c009,d 0xa9694e31706934191981121e3ade3c2317477e81655100b8682b178788e010514000131190824330bc2024520e8ecb4190c850b81a145763d85034840408,d 0xe82220a1682830521b06063504a0702605b784c329714124c00a,d 0x406d418459f4103b020261d0b0cdd78a6d0080e9109a994c0a7f0205e2b8f8c09bb03b06af81713ea00e350991dd4ed1fa6132469b9bc4312550686c1524104f0ef1581b52cf530848e1021af8282b54609921b2de68021340ebd3870518bc2e3b0f03478100e22bb675ba1c8300e229d444932274c3c27460d466299e19346a317a00d51b006bc7c064d859ea184dc10040f,d 0x42c341fe283e562939838d50087459752e14814160312042aa230191616ba1e01d1307101ac3014814e2101d05e7008,d 0x265041a9800a9b0146a44032d434a01d049641a1909438d30d0c84a1c370615dfade1d068f22fae8401384a3a003408ef5f8171ec902c2d970a08067e63a5bfca,d 0x40e5809084164a0d9ac48fc7782034270c214162b5dbe4ec3020a562e8e0084cf2118028058cc1ec30da7c568d4364500851382012a2cfa9e6bca8573d0da6e09c5,d 0x83ce6a41288118033f82019e61498422553387cbf1c1b8d06ad64716466d9c9b102897141258a01,d 0x2161a0fc58a410048b8193b238ca3464875677d029c5843d348af7a5033046e86617aa83cbb0322c2d743c03a260e202013419b389d69c3]
def ordinary7 : List Nat := [d 0x103f6858dc21080244e1692c140c2cddd2c3e1f06bda291b020194d1f3183a2414814ae36090cc3c1c32638920b0c839f60b,d 0xc5766d609aad0c772d124c00a,d 0x5ee6a16138761614059b2d83fee800161f165520a0c2e3103a93085f3571da2000b9288c0ca1b0d9bdba3c1d28850b261f088e33065086af40f8d0244706a318816238a0246a0f8e9dc250da6e0940,d 0x201082b04012651343e1707095dc3f478015c37069443f59052f86808250c663e38881db60689b04d0f945846e8664617ddc73098b39222308682e2a349e45aba2b2fc52821d828a4252c1605b511c051ea12089186214110dbc00d330682f1d380ac506e0a0c40e5d3a990384a4691b1c6d0d274003f0a049ca3b0507a904a038bc3bf11a0763048039e00e780bbf54140,d 0xd4e66c0fd5c90c772d124c00d,d 0x6020e28a46f6a40d8b6cb5b3d15812c335164549505108f417580c4864616d94c8352d81c2db72a9f020764b4acec7d4f0c473ca,d 0x68a3809aa82c343525028040c876848923406aa1fed0747c3227bac0e2930c9822c102058c6ad0b84c6dbe4bcf12494a19b874163d0e9dc250da6e09c5,d 0x2817810ab8181892c3a5e9daad0c772d124c00b,d 0x265df089ba3c032dc7d3315c18570615d54247421045ae6805059600d851083a2b7fc902c2d970a08067e63a6700b,d 0x20203b093256070c8772a0421479313f85a1a0872c7cd8248214402131a7a882300ea404c26518c44a76450b0b058045f02223971541819028242619da14c20521b088674d3d0d42879091041a9b0d9ac64b605a1b621e2699318300204f621e269902e400e8fa78361ad45166c07d358813198ac127405884681d1d0983a258729c10251a9c434620dd24040f,d 0x2161a0fce6a4c19086a3a04070a01c5d5d49a6716325fa2f030fc8a0a0e17c2864c58715c220507050121d8d82c228c9e01ccbf829c36892289df60a,d 0x140cd80e55100dc0e3e03098a10a04225762771800342b0aea2e61f6b1781c985c261ce8d4e9900c772d1258a03,d 0x20442e283e7d050b8687523f003cfc0f81166353e34822290442c0e283587e8d3e181a4aa35020a16013488284c0d59de8642852098f43b3a8704e5644a81c61b17035cf43191c7a2a34aba8b8412103862180584468fe3c02af432325d427020dab033fd079603a2c01c64306a01a2ca4040b09c222668ac0504f6684c66798ac4c0e13960f8220d75a8851c676cb1e42a0e85e041b064b45003210403c110d4e882031313f060d3c068ceb30b21ed4921dda84a1c075cccfd41c000640969038622627b5cb83d1b365ba049de85b8950089437245e838608104b7834d6282d4282659029ee44230e8e2b537838e23f1f893a62d4181d3d29509bc3d491f9c8b8524381af8c09d01497ca,d 0x41a0c59a30460814010280daa5ee34c42088c1a2fbc04cb6191a9645434088405e4d1d2cd584109107be3d1b2d440526b074fc0e21ab836131e1e0144206a8a48bda474873c3,d 0x344092b40e2d0ebc8fe0029172379067a980af211155c4780b86c5b2f2d124c00a,d 0x40e9f1824c14b1b61e82464518e0304309116b415347c4279e115e4529714124c00a,d 0x41eb3095a828950dae846230188024230895318182510c24a016134c83d08844cc6e05864529714124c00e,d 0x2031d9f0287e000641032ec010df1c038a5181a16c30bf307085c28205507be21b1286c047905194282b10735630003025aa0d1890c1426640683ce42f94ca6ff0804c8699070c49620231740b05288b502092fba0cc120a128cea218159620cc2861c25fb996006b9ed0989ed71d16d262b0a034b0e40c140bc0daa0f19e2e19cf4942902ba58e923883cb1e1211f4148c170b874f3490ec32ea0e2158c32011643e16143041c91f48a44e141a3cdca5b4c14c5c348f860a47c081e3fa57056724a5513e343cc0b58ac2c060aec8a5049b82b170b5d8748829ff8a41a52298284e4d116316e24051b0d4a40ec20752832c644834f48ec80461b191b14b09c781859630bc6c502b85f2ce412210040d,d 0x1079ce2e0e0484c1a4f568042820126085f5f00037de985c261ce61102f82c6735b34ac081b0a0b047040a0a02731090205800a581296da0b8201c070b80e2e678b80e2e0810d812f2d124c00c,d 0x2336704cb81b0e32820a00a32883d15f9a46cfe33519d63a0dc3dc8c12c9643e200549c4775149603c199e85901b50f83bc44a0b8a25c0d1fbb7d0084d018f4d8a5c31251b181a0aa701f1532a18179b1f60a,d 0x10f06ca4082880084580c81ca8010a3a816d3230ec7d330f8f0ae19cb82997e31118ccd6e338e8121de69f8202b48880501d06d3416f52122c2c228c9e01d1307124ca1b2909df60d,d 0x1018886c1323253661325dc0aa09bc812161e033c4b6060480c4214031c81c6a2a1d916450703e1c27060cd6fa10ba00d41f1b971f608,d 0x48e9f180a88411f5948dc2d129a620ae1b060186253569663221e3026551aa019c75e7124c00c,d 0x810061a00a24661e3b09ad02771a64ac130a20c351e6d348b3e90c2d84e1bdc00c44010697800932185e9709214ec2ceb1f87425971523ca0037a8483a251078b4e6a1b03104071004cda530c268ce06922f69883c490954830395df0042cdd0ae928217897f2,d 0x203170385c2f068ba753361cd98c453996d8c1d120a54073d984c96062917c4775138f4306c460d7b2121b054509010000be461d87c77621530c041e0e9f0884a0a0447e7b0b050b40a63828e487068903c430541b121312ce40409,d 0xa060d4179184381006aad0c772d124c00d,d 0x207240402f4b650f43c123b0504015eb0b4e829031c056020f80c3d207c80d9a7d1516c6c1ab11101a3f76fa01146dd99346556903636570c971f608,d 0x80c400ef5aecdc2a941bf6f421313c366fad5f1c600169646cb84c3553b947c874360c32c403a1b061940c832282c284a051f4c21d0b0933eba05ce4040a,d 0x17b834482839adc7c1f143cc035f2d866cc6d151fc24a0c94812e28202017e0443e74040a,d 0xd130e912104c6c6e61ad9b2b205ab40c38ef8f4329714124c00b,d 0x1f61a94442091701214120859fc80f80c3e6c1e97214b870021926b06000646a16160222c11004de002a7180679120285cb817380102d3e41c5c103219c58083a98828043658cb2792b8e8340f588944a2e530b85c0717040867f3702c429714124c00f,d 0x62bb309aad0c772d124c008,d 0x1d58c436fe1fbcc68203836c0d130224160143d1fa75d7391d4c82501fc14e0a1f89df60a,d 0x7aaafe0028a0101104828180c5a002e8142ccfc47071e9c4433f8d422340a41d30b81b088426e0f8ccc4bda4749a00f,d 0x1d58c436700f2b0309a00ded143b1487cf8177eb48520d33215aad288c30201f2c8d9aa4101853e37d1b08eea29ae8282c06470489a5c268191616ba1e01d1307100ce3c2585ce2101d05e700c,d 0x2100e0509151050589e4f278f580105605a5882397b8405118080ac4a0281a9e13020c59b41ee00c244027bac574509bc40009638f008821106c8c140358c05fa1d03b7e74038a01dbf03d4838b8c407f842c11820380f4606c84250e0682e2631b5996249fae3b61827010126a19ca0be1a0b898c6d61406154014c8287a5f0c26c2224b2bd010bb1a4d58caf3b22d76c00ebb6041e2506a5ae78ba64241e07890f1b683f8c02710d0396922,d 0xe2c844602830e6020fa0012740bb601a7868cc55b58498a409f286ae31082bd49842043151c29342c43c38135520c0e577c5f8e21a2c82132062f12c0408,d 0x23128d379e9f094251c110d73f304a13684891e35508b70c170841707091e5786a1e21c3a7c16a84c2190ffea042a414283a751108820189b0044a6aca88c7e182f84822af8515864130ea4261cb3a2341a6aa89144a8009a92085ed1854b8322306186e2133888606358a21e6b6d074517a2798c3db40e1231bdd0997c1a3c998108e100951c77034f0c473c5,d 0x3a0ad8875213f2dc90c772d124c00b,d 0x281010e808091a04834c134038841409b8caf207cd5c76ef7a3a67008]
def ordinary8 : List Nat := [d 0x835fc1162075de350384ce4db0f86fc42b6a227af034f0c5a008,d 0x1a2a140e639d95460051ee64a01c12870b0a9030817e78123ac020a01006aac2288001232358080e2a209ace02ae795857df1e9d970e00433824a0160807a2773ae0ca183702c4297141258a07,d 0x1018801dd822d943a352b828dc640b86c9c1e0b114c28a853b846b13d051de06017f8061167a98425400b31f21d448c100aa2184042210f5442c25140ecb5080b0933eba05ce40409,d 0x201620968cd509acc860d1e07c471f0944c443307368f49c4f9a83e1629bc0223a39ed6e2ec1186d54de09040dcaf2998c3810608d80013f10459ea60285d5c342e064fe1231077f64303acc28690a0681c4120afc74410c14c368bec8187b9a7d0d42d7b1184718ce1d8ec2c4a0b2b2da100efd8793100c7de228bd84c4024168b09c651a614bfafe326de9106a0c0b82540024e82130864d05c12d541a3fd2a88a4255e760b83f0987328e4111184ee129984412e1f6fc142f51854621900fe02c2d2cca000280a0cc52a921dd8ae218692827bf061cc46720c804475e05089b02b780b42411159082822638cc6c41928404a280e851f03e1d0f0860a3b09446420743d9c171107cfe233a028391c2c88815110292c0609,d 0x140a14945b1a20e569b30852620d4a0f946150e8b1f81c246e840be0818ac2772d124c00d,d 0x1a9cccb247b32ad0c772d124c009,d 0xa04d60d2b828be267e3308e8214908b0340e4fab29bfa0083c4d138d4b664640205e5d2d1258a00,d 0x24745028214a7e6081c6f24040f42a7a0a8d3f61e06c101a1d1ac6c111299c2a823c851825915a30262b29881367f06c10780451094543f000c9f0291f84c5c4f1710fc3e215861c463081e0681315a27af034f0c473f2,d 0x41e940d84caa087f0354485338f25406460208c1a022519859e6888828f0035006185dca85527459f43cef7a3a6700f,d 0x13121783060717ca43306ab6743ee42c162421a8041a8a058d81aa2211b82e270c0403e364b093b4310d87060058508b0418448312007509d130e74682bc42b3888d5e339384c5148490f036578086b3bc5,d 0x1fe3f8261b08a842ebf9982c4207d6170325c08d04141c15014140c4382848110f1088b1d2bbc43a9c0435118115f8d02ff50006037dc502e48413116aac006bff9d6922,d 0x62bb309aad0c772d124c008,d 0x406310dca43d1c0f8e9fced0a8cc26d7cb96436f02da08ea644a0a850b11d871bc26df8582c2517934852e0f1c8ea641280fe0a71f89df60c,d 0x1747509c1d239a476340c098592204040030a490446831d38403c0ef580a8a106903c192d0b03c192d9d840b226241fc263604227af034f0c5a00c,d 0x7f9297e842d01c83598a006378ccfc62240987c042a3ccf2832e0605c3403edcf40d480017e2e678b94c050ddcce4122a9b09e1ac4194562f26d1c77034f0c473c3,d 0x7f80c515f4d22012346f495101c1b63a0b2c0844e26d1c77034f0c5a00b,d 0x28b099182a1e1210c28ef1581a30b8c4018e107154a0000e9b3282e69868fd5226bf0ac36071e624361b179285434e10e825c6397a251bb3268caa321f97169c3,d 0x1740007424050882e583f379470b2e8530918071048c1a6e8d9320a0e163800a1430830500e1608a06178d822cf5301436312185008a20e0384a1812b4d1c8215ccbae5a05be01456093a6700e,d 0x46c2806d0a3e1c20a801cd629881fc3b4ae2822d9050be9bac1b385aa9dca3e43a3156818625d5e090f6508a20ebb1e144e4040c,d 0x1f6068dc5fe899c6c467e9c4341a05160361c1180de9668e8bcc2c40b4345b2f2d1258a01,d 0x101a32322db80504e2f0bd302017068c92a1a0504cc4316b0c22207238d703207cd5c76ef7a3a67009,d 0x43c7622a7ca623018ccf0ad750605e04e190970985c6200c70c9e6010015d15c14095f820de181889a40f9010f07c1ebd18c321e071a8d02023718e5e8946ecc9a32a8601623091716922,d 0x2030d0af59ac0b3081c6b2404177bd6c0bc5501b16243875076fda648650408643349b0826f78b60cad91993e941468b300ceb9af8c5a52198cc2e1b379e67c5b03a6cce1ffa80c2495623dc7e1e34818f0299394d5e072a0fc3e76478683c0709efe520d1210c1a710d7d026c70e1345eca081e00e574f23c007e0c970a4d60d07824a90a000741b213389740,d 0x34424104241f0e2e310694e8e01a772d124c008,d 0x2074f920827e498a65b405fb3d4d8f099f0569110df8529714124c008,d 0xa0400521fa30506400afc8c52359645433ef8362cfc0f8cc2e111a12a0a6e350b3eb4c140f4222639134300c510004c044107c6c1220a3c0048ac04d903226875f357a4060dc2923ba5bf22,d 0xd150a12a485d12009907428f82fa7c60475681dae078017c4000269ea632e5be481448e66a4f0e40e9372e0e4d08c2254099e58848ac04c56bc1a8ccc4bda474873ca,d 0xaa22ddca318d9ea6109510c772d124c009,d 0x1fe4a5421311005ac1d229a022122e1340e2023148a20608034a60a7b888259707199140afc11cd20b5d84c541d33e185a34098649a1210a582067598ec3a4b0391af83c78abd8e0a4508cf81b098d9242009050089004464c66637d60ce062418c14962e0942628a4061a60c32ba6700d,d 0x123a2a142277e2c10068c2e1c008168a028187215436f1729d445034f0c5a009,d 0xa0407ebca088ff1250870dcc03e64de3085e8ed11a543e74040c,d 0x13295864a41310c361a0f038e37d610c02a476904440382fd493845080951a1f06c981b1b090b44a3ba894c90073c0a4560c1b030c431a30280f0020844a820000a03268b6869d40b4f0c5a00a,d 0x6020e289acf43f68ffdca0d28f7426329b104386a198ad6e3f331587e337e31c30100b81ff011bdb083a2018b74660d730d4416d689586e18189d104341ee782c202b06084121f0057f671910a268d210205e100951c77034f0c473c5,d 0x502036d069403a45914539700848368f1c16c3f51459f53da543e740408,d 0x4021a3e13c7a59086c0115214b28822812128221f0a0d818942d9d430aa86bac0f0d5884c687e969a82c3113284365b4a28533125799c7e41088522c715b8910013160f5b4ae1a226ba0dd810d24e61fbd5ee3b052df6a1f040445414751285a789b8ec2213565283b4b238ea323b3268caa030b804454332864d2313aeb4040b,d 0x9953fd606288704208b5c3f6118a7471262a9f096cef541832e90186c34430b95e0a0c96858402409efceaf81f4a9a00d,d 0xd4d98f53d2ad0c772d124c008,d 0x4031a061cc64090d2b81a27e807c9e27220a07d330f80446111511c6c123a65c153c0c095140a21108284d138d4366e411d44e118c87cd2220f1c8ea64128bfe0a71f89df60b,d 0x1ef0495a04690d2ccb71f0ac368c3a17e861fac76c3a1b69838601f107643a3e5092c52eb8524840be0818ac2772d1258a02,d 0x4021254c0434140c3f86a3d189e4222608324f86f3f86cde16f4f80264acf84cc432781ac05e968812302813ec4028c04dc4104f5681c0819148a8685048ca456a40b0bcc29fe81721e08c51c2d0360d28008131fb0e643009bd82ec705954cc71270786c40059180e501395c940aa4051bc3b21d96365230ce4040c]
def ordinary9 : List Nat := [d 0x1409ac24864ada4dc340b1d02e6310228164b00af8203e31884c2636bea468141f0994cbf509d8c61c247b468131b0219c75e7124c00f,d 0xc0698950690a0cd32282c1d5b10f84f448148193412168282b06d48ac346e3d15d6031ca84654330996430a00a21a8c2f090b41457038d6b2c62da94c60a4b4aced604f0c47322,d 0x62bb309aad0c772d124c008,d 0x516132325266c044b5602304c8483c3f069487a3e102ec56141f834a40a0b118220d218347ec02291a7827060cd6fa10ba02162309171f60b,d 0x5d001458c2b6210384d848e1d78856d444f5cb40b7c0fa6b010d6740408,d 0xd4d980622aad0c772d124c00b,d 0x10f830b86b030edfe014b453c88c0003176987382894430922846253601ebc0b093803a4a3085c36280a061c8550dc983234199883b2e1412417010d674040f,d 0x353d65a542254db242633088d00c5b15826121817985884832090526406a6c272f2d124c00f,d 0x30107054c7fd3200422259804964752f960474f190720c8d21034ac2d104500edbd48d07e540a0fb7e0a17a8c12506685886172b8d8643f2e18ec006bff9d6940,d 0x6a7336004d848ec08f840772d124c00a,d 0x1a98b4d007095c90c772d124c008,d 0xd130e120411852694e8e01a772d124c009,d 0x3440d28074633a5c90c772d124c008,d 0x1019c4186b02109584756855ea300396c5a31c10bc02000c0246ae21338886068c84426122681c961e68b209c1f3f4e83e1d228900c480395fe0a71f89df60c,d 0x1a28710a1a6c88458037a5982025309d9b255b786c3025459f53da543e74040b,d 0x20f0aca83c345bdf91e46c88108e0e4abb18e0a1eee840be0818ac2772d124c00c,d 0x140a153a03a1804aeed7b624de0a1309c1ce1298bda27a0d831212848802e001069d8600d511e8360fe60a4106c4884038b84c2e31079799043a3c13120b83f5387039300d3737c97141258a03,d 0x204419781894581e83a2c088fa3e4e2a004440a1f8684c2712958a4e60e3553ad40a25c18dd1e88c100c1d0420e2a30852101d089e03b7f2b060376c0906c44011c08024110a004c60bbc8840408,d 0x87c3650f58744693364c822260211c43df0b86d7c1c000fc680a4655426122504c20ac0b81c52150f2c0483e081b816671e06c8a80350d8849c0aaf988be0d825b04f8106d34612b149cc1c6aa75a8140a110cd3c5e090f6d82e068942f022880406734e4040d,d 0x1a20325a38190a1064101fa43a7c56984000c1c34a86070485125635613530e746a74e2772d124c00b,d 0xaa02a3329004f81b215902f55090689a29dc8f8c6780e1ad7212118444c0448004622c01bfc7a6dbe0f59b2f2d1258a01,d 0x728902103c8f8403844a0273687114311d05c40420a0f9b671638486d08a103684136a2702c0624084ba723a991138505bbc58342f020a4101d05e700b,d 0xc055dd8090356613045842aec1a8f402461b048263d1e8288c1817da8a2004485936083d0fc362f3d0a853ff3387c02c20e31d9a1bb255b828c040c85ffe091d02c1e7fc76648f1f984ae2bdc6a03cfd240d85e6e03a72249f5f034bca48f0eb187c25bc8407a18bff34540d880856210db434ea05a781c709507b3bae,d 0x18aa91ccb12f2ad0c772d124c00b,d 0x1d056c420109964527608b5c74f1240b40c772d124c00b,d 0x106bfa340c2c84ccef5358c83b1b09844e80e4d0347978098f466170a5ac667f0a64de2b803028fcbda4749a009,d 0x100827e6091a8356a6e0c4d9dc3f039a83f8bd789fa1710c17cad9b04042ee1b638893a004c87020e3928b81caa17198281713099886a0f11c1c45ff06814260710dbc4b10a0024aa1006ca21248028f3461dc34ac145605c220448709cc53a088432104c818480a358306c52800043848268a50caa1315426991d05cbc174ca75e0f119051c7800c00414364d018a41f14464cc1cca045b80c34018ec2807054d81b100d41a0f238341e47069487a04081a05a192b0488e3321d84d956f0034f010228984c4a020e09ca9108185e690f904d812eb8442db412ab0c4451104458910f4501a03110daf596768905ec1b59548c680308090790a0367340,d 0x14080db4b6a318dae3a7896e4e8b3ebe07dc443e740409,d 0x182834ac5273071aa1f0e8b2ea1f3f04056140a11b1c103104be0a71f89df608,d 0xaa0b9546b0bd000203be96e3e99c409a7add1d9b255b786c3025459f53da543e74040e,d 0x41e7333964945b239a5861a1d9fd011f3b0c86409572b5ec4b3096c1e24068fc30772d124c00f,d 0x87ff0105605c36132ca5bd5b7038114425770c49a3a450c40ccc0f881d61fd124022f90ecb84825140ecb51441d763c8906ce4040b,d 0xa0406da0d280743f0088869f74e9bc42f9ab8ed11a543e74040b,d 0xd4e66060ab387f9c373962e8ec08f840772d1258a06,d 0xaa0b82cd982836421ae0640f9ab8ed11a543e74040e,d 0x7f88cf1928b7a90fb8c0063130403f350716ce24e26d1c77034f0c5a008,d 0x9979200eb0b4e8291d094477526d1c77034f0c5a009,d 0x8048b914a4b0d11c1a041ad32380ac340f580682e205a85184b7214b86c8b228ed59700d52e18a71035826163aa100408,d 0xc141a9f5a8241ce1299600ea337dac5a7f2c1e8b017f7a61709873a34f272688b40c4e0f9fa74f20e91448062476fe0a71f89df60f,d 0x40831000e87f100906d1e12089844c1d35c4038143480477b8c3030c4312ac682650e87a46ab78a248a4071501c08c19728ad4100e894400caa0ac620725828d406085aca0530003074160a40a623a2d934161c170a5f3570700aa283751248f7848970a44b038518a07]
def ordinary10 : List Nat := [d 0xc569d83210459ea6109510c772d124c008,d 0xa04003d6713416290e050b225bd8883cb55d888255929ab04236de0387e1d0a0ce541257fed905e84034d42c5206c18590e640cc08169f326f1842f476880e0702dc443e74040c,d 0x1fe3fba21f00a92ce8a890a6cc4b1b0bc3124c90f8560d8aa450004418cc4a6113fe42e570f8209e4bb6869d40b4f0c5a00c,d 0x80ce20ca108c36a2330e08c1be3d7c76311b31935ffe99e383dc0a876d4b66a0569e327e84f75f96139dc7770e9448e114e088422100918d8252c0c432071a8812206490d512129804c8a055b95614424a91e1a16032392a7523638da1a8084cec1309080247207101f819008c8a4101d05dbf22,d 0xc0699d80b80c5405a0876b6213291ecda31d094477526d1c77034f0c5a00e,d 0x48e8a050a078cc0fe0085c715a146a081284c8a05098ce5455100c99c75e7124c008,d 0x20d7f2e930e7113bc5606049085cb8176200dc7f8c67f00c510e23263134e9fa22bf0ad9c75e7124c00d,d 0xe5058a4b38d4288d14ef18e0a12a28c24e0f9f820a90f11b1c103104be0a71f89df60d,d 0x1188f1a22d3cb30b20789018f44b438ac844e26d1c77034f0c5a00d,d 0x60a0d450c40cc780bac0c9c12958844e0f9f820a90f11b1c103104be0a71f89df609,d 0x2310aa0a56170debc26c270a3a6a341043da8ced5eaca43d549e47621b6869d40b4f0c5a008,d 0x41e73282d4a4e64a0f946131b24840be369092b2f2d124c00c,d 0x41e730d028b0183e74e3c3b34818c6ab431dcb4403387c3c7f273a67007,d 0x20f0a8d82c350b1fc369c29234a8179daad0c772d124c00f,d 0x6a75e499a716460eaad0c772d124c008,d 0xff018730a6987c7c168cc02280d8c4955e0884fca1c1c0735eaee81c89b978853018151d0209416960983011af16c4e1213120c8264d8a8ffc506eaca43d549e47621b6869d40b4f0c5a00e,d 0x6020e288200c8200048fe3f43848aa0961e50ca171309d881af885888065aad9a885130f2aa4131b5cfff93f04ff6802473edc0a0e3a01cca080701d24280384a1314520308e008454606100c8623722950040a,d 0x41e731f984461c79fe436f014010289714124c007,d 0x729540c8a98d263f8d16e550887884588c0c47607230744a350b8483a9c2b02410be140901e440d13778c70509514640924c569c0b0191c140f11b1c103104be0a71f89df60f,d 0x2650407061114eb39b63a1fc910c23042ec126c1b0787ee00895026080b1c74864c712417010d674040a,d 0x203380ea5a0901964d01e068903b8914114110b75359c80741811661b193486823088b50c0809c692a015d08c6b0008ab49661fa07012322798cf069840ac28979e060dc2923ba5bf22,d 0x5d0942ad39f02b036a59ea610f77e8430524c0e2fd40d9160a193519c75e7124c009,d 0x2032304625eb553bc46564d060de232b0362e1a0f91ec23b050c4565306e4a4072071a83e891284c8a469e192bc0b0d52e18a75c8bc6b960fd40040e,d 0x20f0a91c40d805a90226c3184c2a654502c560d179e48a5c2a8802869058afa0be57b30689f0c0c870321784c9eeb4126d884505df85297141258a03,d 0x62a3f30845b6694e8e01a772d124c007,d 0xe28680ca6a552a0628b692a28388447c3a660215c41449209e274c89d32364c876841f09a196c95450a8543c1400dfacbfd07496125064afc294b8308e36060cd04727502df0a300034da2008850c00d,d 0x83d2923778d1e29c061643e1c496890c772d1258a03,d 0x1a9cccc5ae3d2ad0c772d124c00f,d 0x7d8aa2d9a334ef3a50c08590fac4bc25496890c772d124c00a,d 0x4021dc8acdb43288815ec3e5195c52f813b84a6b0030258736028282acb1528804070183c1868d90344ee7170d1042c5f0c95c5b042ed301b4916c56b84c2e0b89b1530076351a9148a469e09d965f2f04074191985851a351bb05a00311a866c16688d333ff08c4c20c8c0bcb0355507c36200b1d50838,d 0x91c101c28ec65a090439c11d13c0d148a466629e8123d097a2d70314829200218a8fce2482c0c380d674040b,d 0x1008483c22379a78242118caaa1f6489b90b00e1b800190a20d06830981522140d3f46229eee54785f06e4af0d82080c9a1b2c01cbe72032140890328d97c233a2f8441f0f86ce04206c29244b208762c0a17b7408930ebe41cfe571707c114d2e987b5798d425128881426115482932171309cae4a051f43a83c290c544e30ce40609,d 0x1ea97d5e08380a4247a368a80e9b62350245d2d124c009,d 0x101bceb81c6a9707c2911850dc3604845bc1a09fb96e251320c2e1b718711a0ab605306460f094541e072a84a580f88018596b04d54832a8583b1e049094011bc81430c30724434830bb94102f07198e406180d039df4e06d6c312f0b4142d3c8bffa0e2798cccaf0d844568505ac038235c87046b9072140cd91a20e38110f819cd6f71894061209a2646165e090f6d82e43aba07332287631b305882aaaf0281c715ab903fc44302050bc17914a9c3,d 0x8c56610a505d93743105038afafe984221038b84c2e1e8f8ce7311eac9ead8c04c1a5705095b20a1426c1a0f5823038b84c0b86865058b504410e05960510101038020388ee611660108e2a0395464ae110041a57218205e100951c77034f0c5a00d,d 0x15445bb840308002401ce0459ea6109510c772d124c00a,d 0x140a448a0b6a9b938135520dba1f9e104069305310305118099207f340faf003108044632bc814109c1aa093bef3186bda981a86cee5a2057c1c5b3e0ae162123ba5bfc3,d 0xd4d980622aad0c772d124c00a,d 0x1d024cc243c0104249dd8d142c293481c272f2d124c00d,d 0x40e83108b026800482148c9018455aea0c12032011aac0d63150ac1c46367a9843270e8b2ea0100060362f19d6a743a25c4a3f0e0885b6904368900e28498108e1b0e89df60f]
def ordinary11 : List Nat := [d 0x4025bb21581e81299f2f0093a374781337b03381109feccb1b4e03a9f00268063e1a0d0808a03042b8b0180dd704cdd1e199876c4c8a8542a79b00c21d0e838c621c201ce26f6cd449a1c5620da2cc60665aa071ab1e488611ca00013140640a3038a641a00490682c310810c147e098202c71d2190a0035d028e02b0488c052a086dcf2f0168cc6c00723803864c712416550c3dc3a18190b40c3fb8884020d3b026e204f544fd44f0e2e1c1790715c73f2,d 0x35311a6c14b61c2be000723ca95aab0091830772d124c00d,d 0x204188047a57751d0361b830a8c2768482812951404a82b21186c12be080840ab71f28c38520d9c49a7a088689b72009180a2a93a2cd8f7cc038e223940e02876049a8d06934598e2440342d80281da2018000c91c3e341285bfe760422c40e518850c00e,d 0x4ca56071bcd33001904242c1f8d0400c1d1d8264b438ac844e26d1c77034f0c5a00c,d 0x2f70d874ac093e0a8ed23071b43565ade3c841b0e641ae694e8e01a772d100ce3cbc0a15c1e0c81c8e2123ba5bf22,d 0x41e6b7a8502431b59b8245c6c885649c07054d83211bb022200891c247a240a772a1320d436772d124c00f,d 0x2030a0444015eb0bc2e1361238fe20378f9ba59021184e1c29ea00e270924c142d238d96e3204834b6064a9148a469e190f81f37868d8480b8aa8c163aa10040f,d 0x5232c5f8d9fdb30992fc22d198aca2122a73000549e90574282f7954414b42c4010f091c80e1d0d67c64d4384a4aa2530ec402e30489c10336f1494c19451a4165500718ea2f1f5a018870b3ce7876192380c15269e8f83c09b085e01350d828337e892fa08218ece3a43218c1610871902657038ecc9a3f7028fc250a171f60f,d 0x1019c41815198355a01a73987804480202728464a0e082098b80c61890583a140c1bcc2175f034b6641aac0296b03998001c0da0ce47532053e0a71f89df60d,d 0x1d07012665401ebde98738292b760a9a0f40e7d0702021340f89697141258a01,d 0x404621c2c4388a410ea8c6a1e0f9463809870e41130895142027f93212c32828e0a1098d026c20d296623a7896e4e8b363dc28330e75cb4494300c3095188518a02,d 0x1070576a4a0021c447f9dac9982102830663e231340894ea0c410161f19cd61f7b9b006ffa6908263534839a4ff008a08c182b94858fc8388d543c562c460180101c02fc00f7c2c4f0b0f4b82513379bc0e31cb1675f0401d42280a0d010240d069c0388f8388203d8050241ef801d06110b0a4621f6f038861e22995fa1a1f35e82550d06874044886834521503860807110c1a9873844c4141df002254a909c38642a8599a160d84fe2990504452671980df4e685708ac020380f361434004200415848c64d10f203427474402021198719c16a25545704489bcb8196307628c872850f2140703cac320a2b40e1456dda324a0d84cae070e92090480905a3a0860ab3369204388c610330c591287b3746c111f004840c000e8b1358807001b48982fc00731b5cdc057406c4c0f1b8508e507085dbd152910c3a6a4a2b40e2d0366007ef4c39c14281e81e12247587c261e2a85836132a88174a81b5f6128e2c8e8fc1015a149a12320f4301c5d8bcfc8609084c26ac902840ae9581c6a6f3c8942ce63b159b313570c8842d0912836532b0083c313c8bc30321682d1b43553e834202338122626229027fb5b89438da0101804043806940140a0b4161f360edda641319026b929854d51bb3c2d3a08c50cc86081293dd63a0b9c88c0d871f44c0e73820387a141144806240cc58031e8e87e070d23c2c4a1d8602c28870ed6e43050080c5b0e8f02210758452074810884e14078910922,d 0xd150a18463ba041c08148571f090047e610414c10b10992c24a0485bce89714124c00f,d 0x34409b729e230d8c8e01308ab5e8111abe04e1b16bd19a59b798c214a31b3d4d8f290507c10df82971db0c138529714124c00e,d 0x80ce32966019d7354687afcb06a050fd1d32e104806240cfe0a71f89df607,d 0x4067106251987911e033853045cc3b2d672e840186202406117f85f7c7e080ac84b9b111b1c10310bfe0a71f89df60a,d 0x154170e6fd250b4216b41f804c3e09bd8501a0765abb0c279e22817338ad2206010d8d6021b0017c03118416403100e09f9b1eb0812132985412bb31be814b8700205a7c15a4443204bcf14e0c43e74040f,d 0xc547e610dabb32184addbcc4d6196c429714124c00b,d 0xc041c6bef9102e2da150c0882ad05466bf10804382f1990c265f06e487c110a0a48e100951c77034f0c5a00a,d 0x18283514220e97f5c161a8583d1c0cf101c5f01889b6277092d04345f0943a2c2faabf6e31d829cd4f098b1d8c710aa43c0e4d7fc6b35360bc6cc7903e422220fa30bfd7391d4c8890b0a126a31f89d6922,d 0xd4e661f099d052694e8e01a772d124c007,d 0x878ec454556c438a7a048f5f72a0042c1c3507eea07091c81c6a031bcd23b1b22c8a3b069b43956ae6d856450553c6a1109171f609,d 0x20fa11d01013250607e340de51dc35308d44048848401aab0091830772d124c00f,d 0x344241056c2d027c83e2e030285e610ddb0e08215a083c360b4345b2f2d124c00c,d 0x1488f856911d46c260e1c2a84dc83b7244818b602a200c06be97e210993c9e4f1e81e464f2793c7a5c6e811a432098a81d250d0bc3018208306c006c059bc1a0b356216a196bc24211d075ca23101146667598f40cc71b039e0fe0d914b641068c1aad30e9f02e13341740a1f068b842144a2b40e2d3a860e2fe4ccb7312309b0971881d3c424f90732c84950884fd24fa5051d4bd574f0b81a250bef0bf0317a7340,d 0xc2cb08f23141980d290f47ca95839024011da36be14008521a3515824e8760a06c0e203907a4e691d06e321208ec08aaaf1c4716766aa75a8144b830320673828fcbd1da22535e058508a1718850c00f,d 0xd104ec7eebba2e10290ebc42b2116c329714124c00d,d 0x80ce28c0887c40000407d621322b34480a0b1a434662b149cc1c6aa0846b712874266a0f108240e2587b90622b8442cf243138b81434848f443045888d8e368ec1c40338b02204282d4a4101d05e700c,d 0xa04004235d32982f0cc2420430f9144656041cc101c00059e6470886116140efc4b019ef894637b098e86a16c4ad862c8946702c044804bbe030884d844826e5cc25b13b9c84127cd5c76ef3587a9a012f05c6a1d23ba5bf40,d 0x81024320a170323a0d5184db21836e9b37090bc119119d2e7e511904c4c261f6245116370a8ec000d594542a39a4c3e1e1a034e40a1303c18335b8f4900aab0689a130d059bcdd1e3945a360a8b4060e1958cd8243600c8b340f6d07a10562b158170d0b5663f14847362222afc41b13c846c64584e9b9a080d2b80c920e868493f28854be42093c96ad2018dac6162506d6a0ecb0841d250d0bc355c0c19020579b8d95e1a1692c0ed1130f837ebb703623610582019e600a680c4511881381576156ee2305134c46f9a9186555393a88c644804c44353b19058030a06e9e242e0f8561208810321319b01541b2c1c0c4140719aa414fb01cc643a695450285f852041acb8516a532982838564d10826321914d3e300c0302a330f0349e6617ee08fcb03844d43a11c3d1059938a0300fc91a372871f8744a721682d661079158640909105762903a8fb02e20f2424a53184087a91e8444c55a7080221f0e0b86801230443e3f8e0ac2aac7e218649a2685c509f0911c400e4d0285a3f110a88394088a47624128a1bc25098a01c303282c54c3381a00e148712a649f1c264107a6a00fc8cb050c97c12208488a0a3c1fdbfc3,d 0x5020009250a8063907c29320988c64f0071a874323e81450180b1a4226113192f82c52398388ec0c81f3571dbbc580d2c0055e7e23ba6700a,d 0x1238210a0511844680d190a02914130588613161383236210941c4f7f87c7e36099cb764d13ae05206e3811281489848be261784c6a1b5ab519c75e7124c00e,d 0x4634208839c29a49a48001215599c4267110c74ee1043da913f5198367e0a170c7604f0c47322,d 0x28101f62145644bb0641a008946207ee6500a6a1e08cd4040908c0667096705c3441275a8144bcf14e0c43e74040c,d 0x8044a1c2c076360d2c39864281e47a162c019881c45ffc085e2b18cac0a070b13c2c4f0b13d344192b28c806101d478552b8a40a4339018d612390349ead3c9081d735d04ce8985c2602e76e3b4436284a0f808620198c961edd9056c0c1d039960e4ac000e290d1e2560a3603c003a088d0ec136584a825c1267c46e81ace4040e,d 0x1a2944b608354b4123125098086b0f95b4a362b8385d3b0804db86d370fc0afd780585410b587e34ee391704c4559bb840121f208336a1c047121a51908250257bf07d780987060c60169c067092c2925a29694cd602968599fa10f8b83cbb0d06cdd27459f5f00aec85cbc7e23ba6700e,d 0x2819b0c8fa0a388c2b6ad3408624570fbf41894218057423118e004362299c0c3826a80e65b1a0482e160348c383893084e897141258a01,d 0x344075390621027c840124c2ad0c772d1258a01,d 0x140db0247f0525455111e2b40b80169f056858826788861edbce89714124c00b,d 0x6160829ed4745e841bbb2073106d6d5c0c81123950d948aec003199343e1d110a841018f44653191a83f8c291105289069c8f28509871d8417404826d31294f202d510c812031043822ad0286c347e310e17e1cae8f47c2648080a61008cc09e110d136e4010807976183bcd38425459f5f03e5c830ca1b0d21f3b22]
def ordinary12 : List Nat := [d 0x21c2c1ba860f94429546218898b18b1406dc24803d78f84f27ce94aac0b0fc32542c004016403d79803f1a1a428941f004ce1e11b1c6c096382a774e8c87d0618386f856320d81a764f31b3dc4d71d16ce24e0f0041a358c8a4347895828d8f709cf41e24cf88c064702164552b2587e73ca,d 0x41e1523b18441177d9c384826dc90c772d124c00a,d 0xc569c3f03025c6824c2ad0c772d124c009,d 0xf5462193082085b26aa7484772d124c007,d 0x20f4a080d4362947c243541885d823d593d5a4b82838b60f122fc4c3b0516c329714124c00d,d 0x1a9b300cebc0a8440772d124c008,d 0x1a98b4d007095c90c772d124c00a,d 0x3fc7f06c342b3507c261c0b2b0569a03fb9050d241b45e182b8b66ad1158c48691bc0581e7092935302e98bcc62741a86cd85b08871061b2282cdc6865b602c950b834af35b6869d40b4f0c473ca,d 0x7f8fe1f98440380d84ccef5170a44cf2098fc45932d8a8445001b61168e051f8a057b6869d40b4f0c5a00e,d 0x48e080e054d81b5b0e0d8315687c4015831595c08e5b1818120e04c241ddd3711e382d87ea28b3ea781c380d674040b,d 0x28142c44021c490838e55b786c84bc0c0c8289714124c00a,d 0xe82223609aad0c772d124c009,d 0xfb20c071f01a7c3119aa4b81c2b03870225491050f40fa71e6953980c8e2a0384fa00d27bfc26824e838701b0101c0663132989e10759192b2f2d1258a02,d 0x1fe031213408918521d21082d800574348a4ac4a3c24161f81c24c613849581fa5c245e3a0a0507c261d828b6073c51c77034f0c5a00e,d 0xaa1e8ea370d0027c25844b61f09678306f10a083cdbcc9209a291d49840772d1258a06,d 0x409901e8d93801080d81a5b2c434223103123440e32021c8611f970303f26994ae940d0391c112584c5c074c2ad0c779a161c6250190834012274d0e1d123e14600658c428ea0c884040a,d 0x1008402806082f0290809114101c0ae1c5fcd79020f42d3086cd602a202612082905c9aa1164a6623e26b30b8f9180389628139a982281f4aa402d0f0886c8b12028d9020f09d38b7cb29ce0238e8bcb35a01cf89c126411894140fd40040b,d 0x3532548c5a440c860e01cc80989ed71d16ce2772d124c008,d 0x62bb309aad0c772d124c007,d 0x48e0d510504c721396154115607c626719928b83daa10440005b93d46420405a76c11b17cdc0d69898086bcf0601d4fd3258dc0d69aec3a6d0d07c39d930844ce1f0d8712242490443a75a7b26b2180e244841865cd232da38010c4aa08b20f00a3c088664d211c0281c650403008428b46a83973488e6899990aa0d58b30aa2f4981c24110c02c90482401c6a10a5034f0420c0fc3ab30184fa26719d7cdc0b768f886d2258186485328d1123f2a1cc2eb0a60306cf1118d004063b27e207a890d0366a167246a080e06c621189080300c3287fea000a6248453244e824360f28c505032098642d071905867f08542806189846234ce20c2919331630219150d9168b0c14836d30a2bc281b0b110220d1f9188c2918864622d2c8d3ea380723198017bc54460e7f04e261b27c08b61e281201d4e08334a6533387026140719884250e216d4b6a305464325a8701c0f224d654d7341a46a1d4a07cea7239669e21c45b5864be3690824f9088880223140503070c10ed806519c6446122309c2211dfb91da273687107841ec319095390604a8b0b5d0f008290d41a6445a0e78438ebc01c711c0405609878d4c2116e8f1f8123b52c0c2f229500608,d 0x412ae188198e299a9e4141c800b1320a5f09706644399c3e206b934ca570a9e4241f0b90d1875050d44c431a96022693d070341f7ab6564036d2b95c0e079595c225290ede744b9c02e11130c4e9271285844f8518e07e0e2b8644340,d 0x5ee35008f432cd03850f2113333810ae0c09cf86607108245768ab5d4d509034795561073621e091e9c443c0c81f3571da20061d23ba6700e,d 0x30107055989508804381a0fa40401415e0c24d3e8ab48e120f1558ea10b37af22219970c7604f0c473c5,d 0x132a7ea4b018d9d3e1d238483a62660d0b01f101d8904d148cc8613478008a34129f826593f9d477034f0c5a00e,d 0x2470fa2462fc310c4bc133cb6cb8945f05334625f00c3e1b5b054dea0930b6027ef301c225e5b8f83f583482eb15f09e1026251045c62620d94db4020f80446c909940d459038a83e1b1f8d01a5e06c2aa4d70f8494073101bf729d002b844012b94006adcf2c3709714124c00f,d 0x2e8289940a1177880f5ac051784ad520a3ed85b0fd45167d0f3bc58111b86141ca,d 0x1ef058ce1f0c58c31d03f86c5e1fb336ce82770aad0c772d124c00d,d 0x81006080c2140a235f864323359058ce1f0b1d00e3235839b413150747c1b3d1e825973096cc80d4d8aa4e8b363dc36cb0bb68268d2904cea4900894e01b1a950040d,d 0xd10a4e6bbaad0c772d124c009,d 0x740934687457e42f2ad0c772d1258a01,d 0x1ea82c1c3237b799026399600258038f8382f34a77621e3203536772d124c00a,d 0x1ef00cb91a17860c626471ff44730884c2001e00285b2f2d124c009,d 0x7d8b60917c40260a91e3d3211b24267609aad0c772d124c00b,d 0x20f5982094c428271b21916071c26e3b0b4f907498ac245d2d124c008,d 0xf5622087587d549b62350245d2d124c008,d 0x180838d652661707c13610c837cd79034d6190e04c9c6950bc462544e5a8d60e1b268142d30a70d41f980948425b70b5443838c702e3d0385074512387060260800780690c038dc344ca8c20bc051f8af034f0c47340,d 0x1742cdf08f0a1041bd46d06d54433085f75c9041d0c2201000018590c8615509110e8e76f578ccc4bda47487322,d 0x408034f8e01ab02f9e8282a00c5c636588828641be6b1c16dd0202404040988064144b8b4b2e3320049c0a1004cea4900894e01b1a950040c,d 0x64422158c0241e2a8a05e180e06b000203804b634068dc08b0c18a64e6139b09a4220919c3e7f1d9bab41116c4030bc0504c6a3b860403f811f0b40c4e0f2513622bb2419c0e0486040205a97eb32c39948545c21c58142200a30281618bfeb028963ea4a97060d99c1d1600c285b538e04c45548cc48671b690c99f5d22814020f07e6a3aa48510e8703a10040d,d 0x98a6c290e874519f21160827a3a5e654cf5301426a60282862116c8ad0a27475bcf8107d028fcbda474873ae]
def ordinary13 : List Nat := [d 0x68a854a881180823734106a9a9043a903a0d37c9714124c008,d 0x967ba111e87d12130d04d809f06c28442d199c83018588c0082f0f835283a022fd9ea610dc1a2c8270102dff150c87e740581a01c62f1daac6d9d8209e0dd085d0013089d75bca,d 0x81d3e30009f162b71f0ac60012188d480f8c1f826f2d488184518319c0082a1d7c1a423b4004ee125984b62773aec30772d124c00d,d 0x41e51030c00e0c2380ef60da15d8581bb18e12a0a3c97c911d0d2703429350b11608bdd7d362f11a6090980bf88527abb144023d11bda746406a6c20cd1a804969714124c00a,d 0xd14a20d2b070ac1d04004d207220742c3313010c49c708611817190e08820438190e07281b130b8c40e8b693158512f3c0c72c0e370c2800608,d 0xf54d2951186d72185e02826250c6bc23231d64a409714124c00a,d 0x353169a014423b2383fa21673c1a772d124c00c,d 0xfb0513c2f8682e836dc347a1c2901d5a056382d646a03670302501db83a170e85ece772d124c00d,d 0xf552661118484201c00bf3cd92adbc7e5d2d124c00b,d 0x7aa9305030ca5909c775e9b62350245d2d124c00a,d 0x89d880e4282c46cb0ba003a676d828b019100e16e55118d010423507ebc3b23884161e03f838447075880f9ba3934164a250982c63c2eec9a1d20b48d61964948101638e50e674158a02e133391d461817941bc260820c34100c02094710065016fd180a4f228660a552ea10f5c66d90f874f82749000d518220693048c401a52191986c107111820918d008083ebe790640a130715c3e6ac0928e4451318d321d7f3f45a0b59034791e0908060077707450ed132c817987f524765f155a972286d0481a0f385e026560e24474a9755544000071a80c20145b4a4100b4945a47035ff062b0d0780c303c86ca8ef0f950040f,d 0x100eb252ccfecc46a3ae10d4c53e2dffa50ec068f003b80c814ae07580f429aa963e83551bff9df60e,d 0x40e9f5b0c45a0a3839a36a405060840da109500930e8105612cf23b02a11f8ac28979e06396071b86141c3,d 0x3150a1b05e8f0a1b0301006aad0c772d124c00b,d 0x247f989c83644382c52ca25f7428dd3428e48bda4749a008,d 0x1eac471618210d702a1101dcb440338010e064ddd80409,d 0x1314da22076d81bde1f0fb8c30ad3c86ed85b0f8ccc4bda4749a008,d 0x203b20210a131015996099b86c225ea191cc21113061180a728c9c42625dc042c3042e05ba7450481e245b90c0f7804a90c2a93c8c9b3aa963e83551bff9d6940,d 0x1eaaf8222d349a8782b5f0207a176382c7c4d3203536772d124c008,d 0x21d8c41a0f3723838cc1133a515a1f2584dc4439a8d0be23bab7834764b2401a94bc034e0710e23014b7d14703c3b0eb4db03b1082c2e0837828a6161687840280b0b424576596f5041018643c0d874d05ed115872288703a100408,d 0x83cd65988828b0c60da3c401b0c31c1604608241c9a050946b2f2d1258a04,d 0x231aa330be20092851ad11f010b2eb9a8d0be23bab7834764b4aced604f0c5a00e,d 0x23139a9036b9191ea2e8e9a8d0be23bab7834764b4aced604f0c5a00b,d 0x10d6687c631488e00111107f76110d09cdc5b0e04026a90504c4c4b101ac8a79208a050410185c1a720a1143f106d1e846208bae310016b531e7b9110951a4148ac836cc7c80cea0dec318263d03bcc8da6102ec67d30f09e26b7d085d0013089d75bca,d 0x2913c20035550f0b044042a0521a2841bcc8a01318f432af09058300b1b3f8e53773070904bb8304d0f9019d41a32428216a42168fc0ab78d0c4ce04143cc8c080e0c826a4051c4043a10558db3b0413c1ba10ba0026113aeb4040c,d 0x6a64a0a063a64dde12c06702c01c530a46a74e2772d124c008,d 0x2b1194d854811306bf2069b24d1a2ac317897dd0a374d0a30c1b1fc0d2104e3cf208087681220860c86b0f83886432c91f64960b86c261d25028d8f77f8841b0e0a67d742312ce4040d,d 0x2b16d0086c30808d4327af98243a2c130f80c350415d9a1b2f024040685c201e4416a88d4620183938e10c230380901c20241e7a294281a08076115c0a33fee9d5c0b40c4e0f144a2a24287c25b24183567b10206d0a1f096c9061109840f8432b5bbc8c029a17820e87ab026c82f86cc801670296a280b15c4f520d38c2836f04d0107d8707887650089673f2,d 0x21008ac0821c3902822231389ddc0308bf42d8c0a07d283e21842582b488cc522a2e18c9e3d3c82994ca6504030101049594273906038230d059ca1709251987fc04c8e02b358c88432146a84c0d851a4b8f9018615c560923c301108be838781b4d88e1f1b030ca200a10460650d859e63444a2c1c15b70486667510c40e2930e72ac6dda06802131b044e93c3268caa120228bca5f0a6b4040c,d 0x18ac6a46db79a742a700b8487a4f3330c5b2f2d124c00a,d 0x81c4a2308944746a1e10c02225719886510384f1ee15c05c02da0691056511c0c1001c1f888a14b0d52c354b0d0f40b7d30a402268e0909a60e18cb00a2a091900c6b191b2c6311ff043a9039028a09a0b12c50266e8f008870ea42b2323f0585af20a8cd00da190c8e01c7086118350a3188c3b0e84c281472848ddb81698b82020f6a2183b0c09de4010b7ec7e611e5bc2970033c030a02bff4380c0c860361db6e909a070a1606580070e0fc0d37019240309c7032cd0e8f81a52ac1cc9c1bbe018a2030f85c1ada06194ea293f8296e1108841dbf603a84222627b3dec2e8613d9e53308982c1b35824140e21a58aa431310c57a43215d3c0e93050020d4a87ca922,d 0x19116037b7095883800760f5f4d93c913120e75b01155b10805dd174902085261d0b2deaf03804143b0f9c86c30ede0d9ab9099f05a3360030ca344e37026ed3252ffc0d39090f1b615a4414313aeb4040b,d 0x2074f8709c3b2a9a416071f1640222051fb681a3f864432b4db4cf82a1a158643238071c2182122762071e8b3564f3c03c49230b0a43f2f2d1258a04,d 0x1ef0fcd3e1760643b071a7f4401b6aa7484772d1258a02,d 0x2074f82422a16e109a6630a0a40ba228b741eb3428354c1f280706b2f2d124c008,d 0x2e8288f05a9d0e8d4221e2f88d982a0fe18e035404a456be040f4da805b92c0e446c8acd61206eb04048030288416128d4e80a78c917b480c061e0bc4ddd8040c,d 0x407c61a84992177198c32760c118e6a4661658c1d4e08822d7031c23cd40ddac3c230b8a85ac00405b1e8b5d8d828edf40209e0dd085d0013ae6b4040a,d 0x62aa41288018591605c6adc05dc90c772d124c007,d 0x1ee834ae070c062c63f1a0486ac04542845824900018030fb88863ae10b0365b03024fa2a6015b280b309c8221f2c24e6aedf40209e0dd085d0013ae6b4040a,d 0x7aa0b0710e00061886422c80c10822276aa7484772d124c00d]
def ordinary14 : List Nat := [d 0x3445b593885714dc90c772d124c008,d 0xfb024e50bb7085b20d07c75e215b502897141258a04,d 0x403ac94b326aa10f8d9aa86074f8b6015786c12130f0640a5703a8445aa0b2646679bff9df60e,d 0x5023f38945233f1a878be0ac586cbe89178f22ee1470e87a016123e6c1a178ad9c231c095ac280a1900300dc09af0030915428a10b835244b32b004a72390a03a113c695520e203582be20c89932290c280040b,d 0x43e016d83c18620713c312c2881d461538018ec200c2d4382e09c60221315060e19549f7db02f8c214765c0e200fd5e14814281210834a465ea3cd2a203185052062905240f9d2c6c276f379e42214329482c238106d5819600a1166c07a50541111e44f4101086126042397cac0823937601332885d40d8707887650089673c5,d 0x7409347a71605714dc90c772d124c00f,d 0xd14a289760b4d15fbbc758e0b5900d18670b10c463d9d07832671d55c76ef7a3a6700c,d 0xa050a5f57859603877448b21f10158646f26990aa2851ad4705b0907c0c350c81d36f10898432070e350245d2d1258a01,d 0x4061669862163f1a04b18fed984c9770609a1f20314039d820099f874458f84b06edf40209e0dd085d0013ae6b40408,d 0x3445b593885714dc90c772d124c008,d 0x100efeec470d0e967122e1540018b388c1c6612a7c2611278402e350318c5c26170f44206b104a40044398c14960a91c581bf5a2cbc2a0a13852050997086220fbe86ac057034e46e618329a2105929b1621204e9a551c0448c0114734c2241a0f4106c378ec62d80e1354b080b0b424574644c842278978ae0d120cf5425aec783b4dff91028874381d09c5,d 0x899bdf11ed57b6042c8635e12138601c631ec8cc41b5d858242110054a4e60e2481146118523cd44482c10280a0786c0008844b6160c888683f110d9c82a18819b8137699297fe6c090f1b615a4414313aeb40409,d 0x42c341f9ac3f6548024af3c2084d38480b961d806178cc36280b0899ee2218e8106f688b40c4e3980c24271706c407a3a8ecf810088402e0622dac0e0f93064fe0d2122c2c228c9e01d1307101003f1a09d6922,d 0x834186b0f09086350318d9ea610f7428dd3428e48bda4749a008,d 0x28142a4d1e0d258046a280bc74bed92aa5a64f1842f476ef7a3a6700c,d 0x2819b1869a6e88828d62d23aa83e1f1e108ad5502035a447fe8446ea0ea09f621e2699c78a1892b43e8f3702fc825459f43cef7a3a6700c,d 0x83d28ef0dae6657d3a5c90c772d124c00b,d 0x3de58be891091148c96f50562d04275c2980b3350144a247288b007be28accd60296bdc183717040cedd07458199203fbc1eb3428345dc8038684ce213388866500af05c100b0b82043032d45e5d2d124c00c,d 0x3535687c96137110c75e215b50289714124c008,d 0x2a8399a859bd3e004262687e94ca214e120ce3a088f8561b8fa7c1a5606c5d70983719032050d87148142ab884c2e038a5303f158bc529714124c00f,d 0x80c2c6e0087426860b0e81c45329d88a8a888045090328162ed580bc0b606049f4552a8912842055e8fc32edf40209e0dd085d0013ae6b4040e,d 0x804001306054f20a35848086b0fdda2c174cb44246e0dabfbe2d67089640b7a07f52dc0581c78061a84c74355b8f80c80293003c0a0b0c48731250840a111a544c8730896c22a112c4854191b6b4561c910889a29dc8fb7e0a5b1dcb49c17844aa11d319e54360d0442c69840900c8ebf82178100d8d4a9c3,d 0x6a62d3418464aa0f8cd0819de31c16b25407cd23407268c2772d1258a02,d 0x43c1b29228342f478502e280b8404a8d5f17828c13428c19421606c441f2b3cd2020070c21a8c0daa8008202034aea28305d8e29c90282290e4b2eb00a2805c680a071bcc3a61082dbc4867a8ce4173f0405651092c9609552034848b0b2580e78072c72cef0ab347e780f9feedc3,d 0x62bb309aad0c772d124c00a,d 0x53a30aa9380e183c011041112b70160828824061f150c851842b14828340d831447a130fa2412ff0202622050a032056f069759836104a411338101299148141a641e10f520d69005fab60d8be220bac02812340a04c2c1b043483e830f850020a1b050de1d2c01cd0143e8b4306b091a06a479ba6cf812814c43042040a03255ef80c124d1886c36e4608ce2a037f93cccc3bdabc66620ecbb301d0b8e01535e79602e4e0a0f974130a4142806193c39a234d880f413ea43c251c0907410bb1d1d8841a06998000d227848d8e082a5f03e15868b207330d4a9c3,d 0xd116d64e200e201414dc90c772d124c008,d 0x20d061445808008887cd817a3c50550b978661f5286c69f90a7d944150628830ecc705a64251ac63ae5a05be01456093a6700c,d 0x20f59929e6061804c9029e601861015005c103b79070279f47bc24da728070f547e7124c008,d 0x80c341a1a0fc2a335487a38192f88cd28611874b220d10fabf1d464748c140335c6c482088a1a1d2f0285a134806e6de60f84c3c3b0b435e20c35c4018820f0ec2c292a844418c4511c540647064481ecb8b4b35117c14841193d65ee23de88030896cedc10753821824650f81ae6e30a5c456150462c5a9b06909161d498f3046f0d92b68255674cb85819dad10031d16c687503839f60f,d 0x3539981b5e180c2c4267afba768c772d1258a03,d 0x123820a25161062d86e25818dc0b8689c823168b20440a2b3c8e81d0809454193790c28045989588132f9e8bc9f06240440e0c06d181b4a8192a066e72540900b86d54266e8f0369f2907c0d3623970098204004cf8207854b2e50b8c00e2906a983e3b614fa48bda474873c5,d 0x40fda398fcc2580992c320616d84d6be4ccc0b00109e7830312206db33f1c49857063c9c86a14e5834625c1f6545a08388503a62d791cf2353c8a0b1b09187cbec40e82300e4280704e4d0e4f52606bff9df60d,d 0x6880e1c109da6644aec308c0e49594d54e9900c772d124c00c,d 0x2014f82763d5a2b781e095603ce1251738006fc13298025802929bd68358308e016a390f27937cfb761d0c038f4124db013e3046b04b21e1380c56cb048ec8240240bc0940ef84422ee4c12130484c0b82e3ae10b0365b03024fc0ea7889f4035742024410c22cbf13101c83478561644c163c6da0f4105eb4040f,d 0x1542505a68008711c821d0f53a380d8c8289714124c009,d 0x2a85982c02be8d0a182591b30830c705ac80670ee048bc671d55c76ef7a3a5bf40,d 0x403ac064581a2f469a422276a91eb08611fd4ce122f5d829e726e904806bff9df60d,d 0x8075929569e5481708c799c005fb3d4c051a821541f5982e0c0d398300026531940ea30107c70253a02eb5e726e904806bff9df60c,d 0x11c7d6e21c1c0a0368e44a7c602c041a83e0112035d8262401c4058119084d68138d4258c06252f64e0508868a466018601d1f018a40eda960021133813221ded04b2f70609a1f20314039d887101ca681976fa0104f06e842e8009d735bc5]
def ordinary15 : List Nat := [d 0x1a9b3180366aa768c772d124c009,d 0x2034cbac100803c343828aa28c7023458a0297804b0d325025828ac52731d9aa9d6a0501a9f0a1bfe20d0acd6dc0d13958dfb8f0f41c84410328820010055189610c68d8e7fd898c699abd31841a1f0384a619a092582820aea51144381d0940,d 0x40e9f183a81d635bc504c180b17228178ea30010bf37f57188160a008821100428477a87476e50b84c24a0e60add347e7124c009,d 0x1d04443ec209aad0c772d1258a00,d 0x18aa91cc35095c90c772d124c00c,d 0x40e9a05140d84361856aa1f299d8361c0a2ca1e120f8ab9b0050240226611b8c4a00192a8ab9106a4026af09148512e5ed32c0240f10eca0112ce40408,d 0x714111616c7ed13d0342a591a0aa860e331d8c873274dc2267881085e4e0504c9e645191414133e64e4c214b8333cee120a4740c430904a280e834920112a2693ca,d 0x23139ecc264b0358825200221cc60a4b4aced604f0c5a008,d 0x4700e35bf8061f0be58062236090389f06208a00eb1821052b0ef4e3a92000208ea218018a4a51329842b3069ccce30c32680a310349842043151c45034f0c5a00f,d 0x132a7c8025101280a13410d00ed71d1c825200221cc60a4b4aced604f0c5a00b,d 0x2a83587854317e0599223110840bbf108d0e80d39ce8e811768d478555d02cf4c216da4e87ac8d3c46748684c2025308817c103104882772d124c00f,d 0x203320a059910a9fd33650c2a822202282c0f30be474a680350dae2183327c50300098428082b9704d7c9db3d4c1b0408176192907c258c061cc9421590881a09cb5742a62a30ec441a8623921a710399202017864240d27bd81a4f0e0389e64080d830670101918084e7cda406290e81085058a456094d93832072581c08c80a881980e25b4453bd2b819386c04894d20b039a00d983a8a1b40e18275e01d06240e8141a38886828085428470f8d1d23b0e06c2c4a1d8b82063678b94c1b4d3e40628071ab73793d8d01c0f8709ce01aa5c31251b359bc027505158df2d2bbd70a1a338f146280a91df2112a8486279140ec94050a1282c28174314c142520c9a2717088c8163f81c088705eb40608,d 0x5028588d7c38d56686c5e9b6236804070198c4ca660204bd47e7124c009,d 0x20f3988c100f2b0be380b519bc3e3d3c8d426202b2c485f83b0bc4e1c9da2cb0363d02ae6c4240f40e2dd384c329714124c00c,d 0x7d8b61c034b047b37dd3a120789112772d124c007,d 0x2076e9fcd406208202012084844d8d03ac8017d52094c8ce2c879fa8f184440edb1d3c4b727181a43e650353c40be018e832066c8d424525ea2cd80fa681848240f10eca0112ce4040c,d 0x62bb309aad0c772d124c008,d 0x113de82a5289004297e02908108cc6254ec2f8e08587c92dde65c1e0d844a81154eaac006bff9df60d,d 0x10b2bc7f5478ae5d63a2c0a5360ddbb181c5f5d0d4540128078b84d3219c781f3e1e2686108999e00e388547e042a140df45128a05a1236095061e0f9b4340116971527e081885e55ed0ac60a20999c594f09edc5a34045f038264ca100409,d 0x281b616c5205138e0e4411892c8411130ba18a6109510c772d124c00b,d 0x20409830a2019328c001200a4466b5288240690fadc42f3b9dcefed16791ac66f216158119906197ec330b99ce6ef0a9e4140c48440bc084a87ede670f80c121c2f038040409a08331f0d8b90217728ed304853534140f2c31894142689c5c0d24041b5eaf79704a308c0581042091b04a10630306c0e488049604570846c6c464a0e001468883e4505a642c08570a41018129b01caa6f09c1c4f06a989e98080349e98240b80f4a089e020311313cf12b02970219a0a019ac316e8f03e150f01a24a301164d06e05b6582680b0796a0961fccae0a490dd0023118e0d586220a8025affcac1a0fcc00c4603c305b4a8210c500e234b3a816ed13058c616db0b34c010b504d02d040440882143789e101440835020e06a041a0d2941ab81720c20253d545ac15da9a03310010e8aead1e28c613c0d5f02018058a901e20c1b8161fa2824368f8fd8c64951b0a16e11082b026e3002244a702cea4e8190c87ca16e052b8d079ae0a02016565c7a02712948b93e5c0bb3278031e00cd624050c442099982a8c48aa4142633001120e191e82634843b4f018722584d5f4da35ba470211caa561a820058a0f9e430830984294ce0a1702e7405b44a2015d08c06b3232ca3ab5228a808130c18c380cce1484e02020380e1a138b8541f4c12130b89fbd8da1a1899c58a84807c5a2c089661a42802080e4b0524c0e63130486225142864e8b363dcd61c3b158d5d42205c100c1b083de33b4b25c79ab18482e3b2080f6c053096022140d07c02835e3b02e0141868c4258729c101a2c86e93c3,d 0x5023f38944061b4c82851df5209440d30615c53bc34804bc1b428919028068908672643b8b09f09128293e100e0501b670d036091ddcdc6ef3a9912089093101854808d5321829114481e03120b8080c6585b054506d6c101d05dbfc5,d 0x1a20ed42251066d600984a4840be0818ac2772d124c009,d 0x2a835a1c41eacb05992251ac40242a2cff57188239051e00b7200289714124c00a,d 0x407791a01c4e03220689b780d26917f31422dced3b40185e2d13063386a1b1153e3896858f0ad4326c6611283a3ca22282e351edb4032e0fcd6167142c042903a946e02f16260225076160a5a1180310a89eeb11786ad00cb8079933100b25d0438af08f88b1005988ff0286bec01258d8003f1dac958130a8108c0500030d6045400ca60a358185c1c29844aa8a1a0049d4350d58ac2e14860dc013e0a9006a167bc82e8258ec1cd223a84156d1dc245ed8008ec3a3d25bfd6e2549868141808860c8150204c54332814c10405bab42f3f034626c7a1518515a7102c4643811ae4500d48e18400e22b888682808c130e7075cc5406049f500bf7d14c368b0717c361641834da850286cd84f17f640e2fae828a6a41a20004044613cf0170341802c90b895220a14119a20111028cc11160f40e3c0bb096c1b10009ea2d0c42c368c1900bfa112809c18a229005d0120bafabc20388c0d00a9406162141a15a3e121412aca1f764a80c7a448cad80858830a8820d869cade218b184117f81df41c0a1c80e72073b0354b86060a68035000a887058c81802ca860de211a87ca922,d 0xe82b78f08c5d1c1f0db64aa20470ac5e5d2d124c008,d 0xd4e665c02167f42979a7407a803c345b2f2d124c008,d 0x1ef46963ef1ac60267cc9c98429714124c00c,d 0x2819b0c4c258e6bb87b5a48080b127459f43cef7a3a6700c,d 0x82424560407c0c9b34c42c87362039543a220f40803bdcb0cb65097f83a17069084f310080bfc341ee2c126c870605b012907cd21f090698236253f0bc163a0180cb11415446b9072c5623ddd0817c1031584ef34fa800be09d708028359e068c514441c028512881864710dd24040e,d 0x8086d4c060fc027146760c41b2306c641d073347b4d058643e120d2c8b72b0b86f5f1770a3b03207cd5c1c0203e51810012094501dbf8203459ccd240408,d 0x7bc1d379282ec2a6140241d12a6cb09100b884c4bfeb851d811f0b40c772d124c00f,d 0x41f549996484116b91c828f003500727459f43cef7a3a67008,d 0x6898700794d2061a8f22e1aa81cc30c32d914329714124c00d,d 0xc55b02f47ae41859038110429652ad0c772d124c007,d 0x3445b593885714dc90c772d124c008,d 0x107d5036991e36c022221850aa1166a00289714124c008,d 0x41e150206d9c500bc6ac8340503a9eafc53fc2e741a1f326ac0f8ac5e5d2d124c00e,d 0x403ac94c8ebc06e20e82ff77a06c5e69314f8b6016211424040186148205a8cc228f1a15d0c1a54eaac006bff9df608,d 0x550152e3ba1e8f0a914161f7a0a432820b850e02b589a86612918300082320945aa2f187d760e8a065bc1a0bf24643206a28141c2311e0a8a1e0bd544e13ac490018c9982008db81cf01d0d0784f520d09d1d811f0b40c772d1258a04]
def ordinary16 : List Nat := [d 0xb04c6210c818861114958e04330a40023d0c8f846111a0204b303583a263f2a86d494e050080809098ea845cbf014365264f408e1b061704ff5338483670396e4233d2c0d054618b1c4a40a021eacc7c0f068a42c0bc28458249001d9865c620752610be6ae0e1820012231042cb641298812207150896412c58a0ea0c4a478381c769e1942719024693a10838da0f1221d10700a0f00c8e05524040f,d 0x83418b33a24d1e1a0908406590334c640e381501a4dcbf7428dd3428e48bda4749a009,d 0x688b6b2711721414dc90c772d124c008,d 0x3ec0d869422511823362301bfcce06ce364aa6dbe8aebc9714124c00b,d 0x406484d01d46ca20850ec454556c426e0a200fc19b305de5c259833d3a8323d8266837018127d151e88819e31c83450240563050620384a2ada87857553401d6fa10ba01d842a082f5bca,d 0x2040c1c6d80d1af2424c00084c0a2d3c829261221000861a0904c1c430c0382a0caa05c3e7215830d7e93e06c44796e26433711084a20024e8555ddd0ba4582044c9043009ca4781c182b8283070270640ab7269704e4f0e0b85371108d8c8b20dee17c11af1a41a3c150c83909490817c1031584ef34045285e3a378904a280edfcad1c2a66692e8,d 0x207278f40d2517b00de200af58f813612390501782549b97338e80628071a83e440cf18e41a2812002a61081d6fa10ba01d94105eb4040a,d 0xd13ac2d3a5c90c772d124c008,d 0x402781f0441c4321bf95e136681c2234599600267b6f32a26b730c8501b5cd3063780680d9a1b14564a60d2b84c212c688b4d0070965d0599364f8b607508743ae5bb15dd41c3214000091a72404040da683f1a2f8001c6f13098212c080fc341e3cdfc283e0b94138420c524040d,d 0x62bb309aad0c772d124c008,d 0x1008fc32695f05180a2039543856350f008590c1042c2a128743626b4558f8130811096252582a6c43d307c10166f1bccc221d25036bbb80d702a15805028121d044c2112a96052191e150d46846908268b290fc223f114d0f68c01e0dd4161167ca47304548287f7ea80040a,d 0x2121507f2ad10f83400cd138f7dc3b6f05831620d998342b0a9d41b0e1f904106f68b330c2d05070649a02b6c307a0dad4dedd1b1a4562f5970052057c0e8bc13b581ccc1c2b0746a131986d72450515cdc0b7a8a0768d80004263f039404e1111835a6420791c101c1412c143509612e33134884b819b88868c8b0b08a19c2552c154590c0586a8223140fc6d0d50865b7198a894040b0a04822360f63d625099022bc2401d09c3,d 0x201191ac62190284c6bdf6901c9e3d02ab01c410e98bd60282858c227090991c3d0286de0520b858fe1b179fc28178b8684ed54eb5028579501b0664031c3fc89069384206663900f121313f06111f9ed7b4cdb81848240f10eca0112ce4040f,d 0x7bd1a188a4d22363b6f723e02304243c0314f621e13a39812f2d124c00d,d 0x756310d832a8ba227fcc2458b711902416cb5121c0b0d3a25e79250263209b6c4ee10b85e249d0ab49441c10398ae20143300c15370a80a44b196a3f4e1310decc87727c6034fa5ed5e0d511a866290911c23300a2a83848f2054b21b6c9c8242d418c4e81bc70405645041b8eb8f4585ae8780744c1c494a89d6940,d 0x1189cc7e6198045b6183d06c38af2fae830c32dc70c60a4b4aced604f0c5a008,d 0x132820a2033400426320d0f9f029008a8fe275b34832054482216a1050c504141a68c5818210459e2e03b5c7472090f837640221cc60a4b4aced604f0c47322,d 0x403ac94cccb247b312c0c314eb50186b3428c00e4039888a07fc880000d21e9828500bdd9724265822aa202beaac006bff9d6922,d 0x1eaa57c2b9090a830766aa7484772d124c00b,d 0x1a27581859fd5c90c772d124c008,d 0x1408fce2308887c401b6a80444c13428d18d8109d4c8014c85832064585ae8780744c1c494a89df60b,d 0x80ab0192b6708428af02c0890068d6281f069092c19198053831ff23044a913154461711b0b5edc140a02452162930669091ebee9d6a0512e0c4801028a1022440c720c847a68703be009700bd66d2620dd24040c,d 0x80cd81778abdb40e19060e8346b53c38575fab92de007060cc9f090b6202f008282666618a174166f1ebc6952c0185a743c82826670c9a526a00a9fd0ca71e8641bd91e1881d29339a08e4d26de10a0b070635e430a2a88cc03322fc1342c050b8241167d74ee12ce4040d,d 0x4249f072c4de4a0b909766e161d9c28e8c1a8e65803edda4051ebd5d01b45598340af10989e78db0cccea21c07260afbd1c4501d1a8e93614839c4461b729d445034f0c5a00c,d 0xfb04e3504030ca0a3b1b9807cc9c98429714124c00b,d 0x1959404e3166fcc383800149cc766a9042aae60044aaec09a420b9c18844e9c01b059606b6a129bc10090439e08288362f0b1b122d617038f9380e2f848aa1d1d03ce603268841c021b198342659081154330868258238010561f090a2fb420a04924e85095c640e386244c4b03024e41e2db63a6630810d4c124523c2211111e42742050080c26be0780e0e490942c340b0705aaff51980025b41921ef308ab400cd191ac38cc091e6f36f0e964364a028ec6226bc418c202021438a1d09970820243875161a3297c2c7618108861c1c099e83d7aae4717d11128283b0745076071fb299e1a2e767ca2219d68206217ac838ce4042dfa53806f244381692cfe141a58268441682d09ae,d 0x44f7a42d6c435f319d378220c03862743f848dc1b5507c78b22c11c0e636b8d810255d04f1eb14e089f81330bd0b035890bcf26f0b838120e3330c447942836361a377f4a45026e904806bff9d6940,d 0xe82221f19071cc203d2ad0c772d124c00f,d 0x201d63fa9c149185052040188fa0d160a086a581022d71881d08c882bb98a8780d2904cf20a58a0c2f69312329c1f1d43876120d3a91a9e74941f60f,d 0x116a70840831e648a0b20bb190272786ab826a70b0360846227361ae6bb8e0130dbb410281427c1cd215a3d182809548c46c13839341a24068a62a2685fe65b148498c282b0341e3c089542e3b49b2882c3588a0e73b082b159671e3f4a01c191a8005400c5ca582821ce34701aec1c61c1191852f3bf1051ef009815cc3cf2094009347800247f821ccac13c1908100c1d022f3660e31830360c070b065149d104350fa6788152e28daa5c8b2e4303b00874ce2c4c81c24110e2386620428056eb3770f402e8258d830430b07158360a018bf25178587e3a966fd7a0e180c98470133040813555bdd8230963ca41406c38341e21b590a1e088501c570bbf541f2,d 0x10f06ca5f34608f621f65c2c0e03133db120e3787814b84c0601847ccbb05d25172617188e2150583f15ae63e13dc1d4c8b34898438890e2443c13198a49cc2010189e633a0747a1f8ead42c352fab85a250e84dec170c071181c0e12b1e160c8191616ba1e01d1307101000d4a89d6922,d 0x41e731f98410131b06163c7c9b10289714124c009,d 0x344c39f2fc340504c9661788c08e0629a39812f2d124c00f,d 0x80595020c0713e08039c4831f073682190158570e706d91c828f00350072709cb803cf14564a675088fc284a051b01e3c20850b8241167d74ee12ce40409,d 0x1741cc295fd984c97dd0a374d0a3922f69018470b02237229500408,d 0x40238178aec61a098b186113401c2a0478851006f3888c062b0e2716e4d03d0422d6b60742cef0a0b4c46a1b1d800425f8444c4f6b8e9e25b93a2cd80f1e0783211e9a1c0ef85194ad2620dd24040e,d 0xe8034d91087c6a74652ad0c772d124c00c,d 0x7402a400742d7b08878767f1511cd2551051064327f93f2e612d992c2772d1258a00,d 0x1d001ec96a1897831d01f178ce1631b5c2e205f040c4da08304081631b5eef2f2d124c00e,d 0x203170385d322b024000d0600e9868120f54b31148cda22654b46475e1992c031f677dd3ad40a2e4de2019368641c4b28468b712a00941701b9446d614611042200a908e6e0597daaea1a0504436139c83cbd5711c285c0d0a2bb1e6709673f2]
def ordinary17 : List Nat := [d 0x10393c7a100db48222a0469020526e04cde200ae1c501902b6e20b1660787d997816cf20a570a01c6a5138cbc13484c01aa00995c32149a018e41a28121e82ad2f6cc4260b1e36c2b488aabc0a12960a88705eb4040e,d 0x10084158172c04cf8579f9091e1c0d0bc33584181aca362b14c222b9b185b47000877e80e1947c1c6a1e3183a62060cc243839701001d1d1b1261a4109de4941906dc4267110c3fb902250aa11bc14c62269d0c44c4f768984cc8df2e4240da6a76322007108344a0a23e64850bae86a66011cc10b6aa98c3827088969e00b6840241009171b8e11d83a28190c30c4a6b067a49c07bd9f094064d9f029959a300cc250b1ec5a7f72378fa2f074750a070e8945aea0706141f2,d 0xc54cc123fe005e61622e04ee75c4345b2f2d124c008,d 0x42c341f854b85552398388e1d0f402111d1af523e6316c3e01461790004418ff1a751384456183d0a03823088d172b7fc9c8e4280a1904a03f824a36ee4a89df60d,d 0x62a1156805f10a58018141f5d32e7e061c04410a67110d049d5c76c30772d124c00f,d 0x1a275834270c0327623a5828226611039e69d4281ca4121a80438691a13cf017102a83f2f2d1258a01,d 0x3155260c3a1414dc90c772d124c009,d 0x2074f8c0beaf0404ce6250e85cda2a00cf440b51f9d834170a2c84616110cc201c246206c580a5e4529714124c009,d 0x103a7c387116bf41f28759fc2c5cbf1a55e3dc3054285606c5c8a0b03122974b86dcd8994db0ac5e5d2d1258a00,d 0x3a0ad884393008f948e11c32380c7a0db67e21302a27202b4a8282605b784c3297141258a01,d 0x11c0544c2c588a02c7c36000d8031117c3435438846491040b47843039b0001a12984e0170692deade25029c28e16020641c210c067160b8984ce509988d63219556e22abba6c64f0490f4321d0a91f83121428e274cf14dc76ff1b3ad742311bb1583e0b9085e0d5998c7c010e85cac1c190fe2c360d05d761b490f433626f0683e2528114cc9f0907c6a16c10c4ce590e85053a832011040d4a1545a7908b3c5ca6028d4eadb0532c1a6a0f109b23ac95f86833310765c8c12a003042230ef702972a3c2a1d7a05c4c270a0741a491a094361a3106e9340,d 0x8044c260d9491442250b4323406a6cb0137b7dc78a1088f85614338cc5282661bd36df160fc56b90d0fc0b4a0e15c9b3513844aa232205d321e5d81917e0ae2f24a78d280075791b0bc5233b5a200647068bd3a14ba03968e8,d 0x6a6ad3ca9014d74004854fd3d38886824e874d61f400da94630835d9b2f2d1258a01,d 0xa04d6da048202c353281c2d1a5a9c3ca23094a820ac29460267cc9c984297141258a03,d 0xa04a2421820888061501c5a9c0461da6aefd0a772dd0220cc666091412b2f2d1258a00,d 0x1079cc27412f8283c6ed487dc63009bdbee9d2905912772d124c00a,d 0x2a84834ca400311c50a0b0fc68342b0a825860c34029debf0cb343429151101a2f02208461228424dc34623dc862253f688614022cddc031b22cd307228652e282047460071b914a9ca,d 0x3ec7808d721d093b44a580f908480509a18acd609b884c67d39787b5a160fd4a26490f0969714124c00b,d 0x227bd0c2b6210b8943a17dd08000082c804ea21038817c0dea0c3fc0e18305321902ab83c12aeee8dc51a119e5afe1946430411881c7c1e518e0041f018d80e1125879fa113103144386c8443c1c32638920b0c83969c5,d 0x3a08891c020a09aad0c772d124c00b,d 0xc94901038c94422161bc3d7d638004ce2c0b88c974372c003ed64716466d9c9b10289cca5a4420c1982462262a9b02833cf09ce41e5ecdc7e142e43abb1e140640c3b03484040d,d 0x113dead8af2d9704c162e1040119238cc3c78814c45204e28351429028819ce2218e81190158545a06778d4291f132a43c292505c407e8096c583f0fff98c537309052052b8047e59031be780e49081061c32638920b0c839f60d,d 0x583b04010c26682b0687f993821c7f35069e1a333439a334d71d3c4b727459b01f4d25bc4f426138503a830c1384a9c0dd24040b,d 0x203b227c61430c8a4c2f7138d746d32104c5c074c05d92111f69f07020d9b05e42179347d430bdd822203ab6c1428338f04c6d099a0dc0b168282a13500f0522a088786846090f8400c410780c830f359400d2c2a4220109b0822dc116aac006bff9d69c3,d 0xe081c151936d2a251066c1a2403baf03207cd5c76ef7a3a67008,d 0x103a7c70b6b7028f82a348843f30472093a3227bad812f2d124c00e,d 0x231aa0b69aa97505c371f268fa2e8e2e064687c1687824b21a8486bc00b87d602f8103490764b4aced604f0c47340,d 0x602bb8c216222b8d3c08435fd0282cb01c0507c171ec902c2d970a08067e63a6700f,d 0x231599d9063b0f8001a4e050607f05120b40c3204938ae04511a47c2078af86875070c610254d95819491188176e57b7de0a1658148364e8103490764b4acec7d4f0c473f2,d 0x3ab1886c18510210810fa0c099661c4004c6d2c5119028d10988060084d0bc1c91fc06c416d0290c2c5c51914221f1e87c2a7f6230836133182f77bb138606a08879ac0436969104c2c068d4741d57099ed3a2904358671d05b7075323d4948d23638da1a00e591012b389d69ca,d 0x4105c0c84c6c0d948817c383a029b2123c8584abad984d56863bcd3b21e50bb43b14440310e620dd240408,d 0x81d3e3265882c6b7129603e133288b521f0b0bea82b0dbb0342770b85aa9d2410430772d124c00d,d 0x83ce620181a43ee60c1f4ce8715824d49028063a24ab48ec300b2f9c418161197ca42c89188d41f128eeb411410881ada191f8d4337a9484a13dd0817c103104882772d1258a06,d 0xf79b132060acc6100d8205a7cc9800da923702c429714124c008,d 0x107a52240858948a42c1328c468c5cde4f04540830b83b3c044b2181015c345f2b0918c8c08d88881414058afee1da0f770c0c2317809a30a07c2b0d9b04a8a04661720e9387114a9757bba8020332cf81d64858f0010e834b0010e84b1c0d26a6171973096ce2772d1258a00,d 0x1409af313b7b7215269d487d9211a18851a120b85c7ec21804dc4267110c0ead02c5ee61b358c838c7190344eeef44ead0520dfe03297141258a00,d 0x47015091088c19d9160526787871d01b2f898343f0e8b0107a09068341b138fdca180714464323f068b2d20392c6669129c36e5c374dc061ba483a4c2b6c01c582009881322c08938f4121988c46233a894185c510bc0c4508874109a438441b14f50962814254f426662b2d824620d84f74080b3c8361c0e06dc9200218a8e149a0210a8f011511f640a0ac6280012403f990d198a40a291d00e83008a024130c09cda280e8349234bd095fabc0004c8e868b86e9322,d 0x40213110858615188640a9feb1c22e8e2cf74285573000741d93154222b18889f41a072a88c520e8ecb41817850b90eaec781ad6b3ce40408,d 0x3fc4600c30b0288a024360b1fc223eccb25acbb0d8c91e424ff58302d3082226010e85e3a5e0d8715e5f068f3540a348ac5f5d920585a122b8a08067e63a6700d,d 0x132a7f0e7a090d7f40a0b2c0700d539f0c60a4b4acec7d4f0c5a00c]
def ordinary18 : List Nat := [d 0x7d86f9b844961327dc90c772d124c009,d 0x102134a60a4c958388921d0c53ff1a01d9a2d11078342b42814b66f1b2a8235620fbcc414088b4f373e084f8c746549594174b30038d845a6aee7c83c444c202104e1248dd1b86e294ba30285b1185c64140d0503a0d248068d413106e9340,d 0x281358a01c780e8742cea218a029140bf9002d21a1d130e746a74e2772d124c00a,d 0x3445b04b0c636bd9988120f8ac5e5d2d124c007,d 0x38b7384e840a780201e90630d4117c530f840560e00038383a104064d0903882030e04292141104aa4c213070c27606144020da109454071210d72571697214181d828140104845a3ee3730c3589070c066fc2c912e06911104d86367a980af245004460c2118c206367864247f4b01166131985f223b0f1c8a0170e1c44b80129bda21824190480a400083eac0c86c64d3090a8681075a6006cf53388f0171718ae67604030e6504882216180715c1456010041a760406c38140f3f6b2152401c341e7e958643806d3862a10f8a01c78069448e4e020c8380d192994c3e67b227c222a8f4d23e13320389b611173c53089a458c429028e29a0309026260414e2e1c980808a0f22041581ab589810130a1c84878db0ad221fa186422c8189d75bf2,d 0x100a585a362880d248a49a3d72aeac0346a076b91cc2e029853ed9a9f070a45f4b0f9b8a40d8fe6f9202463ae5a05be01456093a6700e,d 0xf560a6f109a8a89c22aad0c772d124c007,d 0x7f80c288f008470f8201073d8d15ecb2193884cf6023cc22722fae130d30d41d5e25527685a0a69830000d2b0503a55068c976063c0941c57038711c1f340282cb01c0d422140e8686cbb108503ad80f104245e33a1cc60a4b4acec7d4f0c473c3,d 0x2030d0ac6413217d42612089f0e6231186c6376140b1e43c1f0f9800dce0391813159c1361686942ac1a0b11416aa2784c20d60a89c6a08380a46a47091b86844c9c99ba3c041b80e182080c59bbd44fd966f06ef4ae07090058e061204f7e8c098adb304359643e200aafc422f65408346212874920b159bc84310ddea08710c524040a,d 0x403ac0625022722682c5418254cc304a0511414e1470e8da122e064361db80b4c2142a0958c5b598c8761b06196301b0d904e04a0b821970a091967e0901848420bd92bdd462061ac5612150443e3afa2f8224622828941c1e8654e03c7890221428070d9712ac006c303fc006c0c23860361c26844cc136b0a02c142b8a07611963eaa41f9aa781c370e839f60f,d 0x35399a0830353a5c90c772d124c00a,d 0x20d061443e501d8382a0909004f44147018761d1f10c262b4287c101a400eed4b6b207d4479428883221cd35c3e3dad1473c0ccf6bc406a38852e82d8653944381d8ec763103f70245e3381a48bda474873f2,d 0x8042078030b9781b14036a84d0fc1c621a8482804cd05397c75b1087c6a74b92189c1e008442382428042211c10941c25692268c2d9a300cc250b1ec1a3572378fa2f60a1c423a12ce4040c,d 0x7aa0a6581d88420923f65ef39134523a2d992c2772d124c009,d 0x1d58c4360c28c585f200fac133190a04cc41d1e28de65c87f5b820961a54bdf4170d0ca952e07474231036f2e0a89fc44a580f8fcb2140f3b4760a298281800158bc3e0d2682c4c10642548e0723014fd3a4c914161e391d4c82501fc14e1b1f89d68e8,d 0xd4c293343e3022ad109510c772d124c007,d 0x68a6b3d4f38b96ae800a88705a0cfe17040080267f7a61ce613b364aa1b93064529714124c00c,d 0xd4d987fc00bcc2c40b4345b2f2d124c007,d 0x62aa40d978267414d9988120f8ac5e5d2d124c007,d 0xf552a083810810b11fa83245523588429714124c007,d 0xba0e7ae180ad0a0b0c96586307198c32470b574662ff58486c00c38a1b606e38ac2a281799cd0a3922f69018470b0223722950040c,d 0x40fda28d501a6b1b000d4542387d9430020701214090c0401421025c63010970207cc10b8902edd0001842001c5965f280e8401607824222219c082c2e1315c5c2e928bb1a3a890364c2151cd868f10d9484774478682fe58b440ae06086f95a07098141028208442879782347806870ec241a7502c0d7f1b83969ae,d 0x100a24500d398001a318083ac6312e0fc563204900162116293061d2f7dd3ad40a2703a0d1e07d38161d22c4e720f2f41c786f0ec87650fce4040c,d 0x80ec88a052d885b2120d40c9c143c4b62c1f861ca080d05c2e081410422541ae05d41c32638920b0c839f60c,d 0x201088b2341b4c88d76191aa0837e2d3844f02915a27af034f0c47340,d 0x21c448a01a510ac40e1e6042ec4e2e348994c17697b421b009a1ce6000604a05326e0588c0d2c0d1fc0d197bc5401013d418190f9342e8b0e0b4148511188290d660a2d4d93c84598340a170580c43dec223e1006cdecd1b00084bf149c434151b1e8ae190e894ec00f2a484b6e1a8fc5a0e465e82a325508f85f5a30b4821a08cc0400c4a3323045157342669bf074480a110acd6090726836c3626f74a900969474bb0a3443e138e87566031b0325a4603330b8d1548842541478c024760d0042468035f11e30618711c650693e0446862a88c520e8ecb41817850b90eaec79581902ce4040f,d 0xb2828a50a208ec45454440edb033c02656fca2438141f0e8e6130696c641c000c81a7609b18b67905531180c411d8222206b48f49a498b7b61408b341c0f8709c1865198ecc9a32af7f462d1d054d0c70f86c8453231716940,d 0x28106289e6116f070b1b204c2030bbed9fc142839871480a0343c341d0c0c8121a490080d0b6205862e30101122210beaf5652532a7e809018442cf26924d1a13fb9051e309bcf8b61fa8a14175f9ea4c1532aadb8366b268d3380e0c217486f0503864100086b534a140d44c6c17870263d0fbb200344c8347eea69897a04d03be84ce31e8a81b135d9044813080ff49e02d03934147503448250b0bda2a112ce4040a,d 0x1a98eb808f0c06c189c5d8a530e70510823930a010325d2d124c00d,d 0x3ec096e444012307c261138081de16c1059ea0e18e7d1825478583c0d7b3d89ed71d16ce2772d1258a00,d 0x1eac28448838154223e640459ea651871b2550dc98429714124c00c,d 0x1a98b4d06e0f820847a8e8bcc2c40b4345b2f2d124c00d,d 0x1a98b4d007095c90c772d124c007,d 0x10101c220d5a8a03613449180e2cc88cca0270d9ac3a900385992141487f585203b48cacd0d041b605102f81a323580a5af713b9c91ed148604a2a93a2cd80fa696e10260ec51107023c1525042f12c040f,d 0x4021219ac85a79129a430752e8140d2999f84f5f74eb5028144682a0c2d102efd2eb2fae3101f101082c33069084a163d9183c5c0d1285ec11d4e4040b,d 0x10146d9e550c0983413aa50e0a0b48c14160333a305ce0230d81a0c8d869f41c9e06a3d87230d703207cd5e9883020648308130762888383d0b20d29094c3042f12c040a,d 0xc041c85ad8843e123a0a4743f16b18b70c26d1c77034f0c5a00b,d 0x2162386ca41b0d19c5814088361e895d861181c70b553b947cd5c76ef7a3a6700c,d 0x1198d8264639a4c0a3f348d826726d818e1071f81c30507896c0db72f0ec9c0a2f1d916450703e1c27060cd6fa10ba00d41f1b971f60d,d 0x6a6ac09810c445c91bb3c2246888ce51030c8de0d0a9660a6f645902013595555a170be8a8480090cc388e089e2b0671d55c76ef7a3a6700e]
def ordinary19 : List Nat := [d 0x100eb252cc030fc3235030dc452051802aa711c1c056285490eec1446ffa821c32638920b0c839f60e,d 0xa44c4143b115151103b6d052683a405b0514459052a101bc561c005181401091c856d4448893218210003ae68b8717e3a8d897b42206b48526540058e8930d894264676fa34c331d993465506938562f32829c83314971f60e,d 0x203382d5481a02252475e00c2c8f9a6b91c828f003500727459f43cef7a3a67007,d 0x7d809052ec02b10887a38a902167566a0f0483aa31c0506814168505b8c4711eee7cc9c984297141258a03,d 0x13f04b18fe394dc2836178046a12db0eb843c6892c6b5914010240c4820172bf133458852090bd4e231c0241a902f908e3d11a00422620dc2cb671270101890069abc27e098754257030280c3f25318d4336002b388b228381f0e1383066b7d085d00ec1f0b504146d97169f2,d 0x101d90ac1c5bf8980132c870904b410887c1b2d8044c3e00a2489bd2b99402c71d8850e1c32638920b0c839f608,d 0x17b89182cd03b34e419669941c41187011a137110f03207cd5c76ef7a3a67007,d 0x836522d3401c25971604cce1a022081a728e0b7faef613685e474905f7c5c1f7e3f2111a0c74f754c06faf034f0c473c3,d 0x1f6038cc12c5af86842040a2ee7cc9c98429714124c009,d 0x13141895231d58418680504dec4b0f8c74e3f15a27af034f0c473ca,d 0x89fe8130d1f08a070b0a7ba1c20838604d1988f86120d921c0225481df4146c069944d08075a3331d0d4e8291d11056d49485056130e0500cfa0e0512438230f802ce0557552072a188296d0d0cf929a6c41e201206a8826430805994140e851f03e1d3d01c251a89418cd1006293ca,d 0x80c401b0b34c26270724455710c0bc1a523308822160b0ac24310814036510003ce6022c89858709a9849a290cad4040106204001c731162e1b0b0f54a205d2301a66658744a690a03896161f8783a73a7080199e5c6208e4101aa87415340108e01132a4663a0841c46892316744134fe63c00a0d908fc430991cc24109a245ec08f8f40e760a0d8d80e4286d1832071c58fe989834645f0695ca62896708506c29c649e10560953e25188f87e3c0bc8c40111f0fc6682021285b9ef005a5810a50a021041713d78d2110d42021a322c4e27ab051946d0d62c38101523064281e878ffbb150b7044a0394064070e0a02c1e6549416101201c5ec11b08868203c7fc941d0e2265c25255490940,d 0x1078573c1610aecb959147e410131a84a962f1d16ce2772d124c00d,d 0xaa0e6252b20c38c7e611c6c352cf7428551aa00289714124c00e,d 0x3d52fabc100c1b074bc6d1511c6ea0c92c826080e1d612af4595c429714124c00d,d 0x62bb309aad0c772d124c008,d 0xd116caa09a0822d717987c6fd6d0269664d181c272f2d124c00b,d 0xf7a8213a10715e0a39049ca1b5ca14680c35f8422276aa7484772d124c00f,d 0xd4e6654238a40adb3a5c90c772d124c00a,d 0xc5549833398864283a5c90c772d124c00a,d 0x42c341f8b02c740cab4f2120a0612400350d822cf53084b3e30d96c0c483a1d44e119a89d321e391d4c82501fc14ed61f89d6940,d 0x10084158172c0a40278052ec1c4116b0c505128b21fcc3168546c00350d84612311aa5a132104d76ad080d9dc0fc91842e720e84c4a2a09b3592136f070bc074f8c1862fd80a25a161a81d5b342d81c18b3840ac4c15021aa5a131e81cc60a0e0702c2d0991c1c383d81db808218c73e530d86808b365cc1d066b0840ae128e02f963a52095129a1e04d841c9dcee76ab008fc56145cfbce3b10f2493e1a3a08118351f8b0062d1d0ec480a29a341532140443c28960407fa4f04d1dc4252023b041231398506088a80e7a1e81cc70d4981c1c576c0a2bb1e1409673f2,d 0x804ea760022d8445f9af8acfd0ab6c58743f8b4662b0107e8a11043676a1f043b02e4a6c468a1e85b8f4aa0d2dcac233c03adcc6ac198596e4f76898a60afd904286716034782b488840e23b410db81d0a06048160b6ec341a1e814100f5106ccbc409670a0102581c520e170849a190d1e0342b429e8541f1f845469512848668027bacbed500b1050150f6d44223aa8c466177e17c141f0e8bebc140d8208a3d1585039eb0712c3007623dfc41d791fce2256b2dc643f104c88c3409718e41a281225a180c12808a2350108c3c008282c410d044501d1383066b7d085d0013100e048354382e9a331a87ca9ca,d 0x714460283128042c81c521a3c2c9600d1f8d44a205f8a95aab0091830779a1621e46a081c28493407410252f12c040a,d 0x104914140e9b354455a0c1042db70909454d63e74c5615eb033cdfa1487c24a0c95f852974606942121009e28074f2267b98193c430712f12c0407,d 0x8048a6f100570e2fe6bcb8415198bd800a21f94dc3472050365806bccb8f9833c83616148713614989281506490d425c639068a04800bb42c78db41c46220c971f60a,d 0x1188b1481b5c83104353d7dc3f5e448e0b6012d8aa506f21da4c40c328d0ac71870ec241a7502c0d7f1b839f609,d 0x1fe031201b3e828b15b1081e2e8e9a97c477526d1c77034f0c5a00b,d 0x740c6078309ecf0254412c3da0be142e1a0afa83cc48c0f5c90401d46181781024080c044227a268b9302e73a353a2e5c06430772d1258a06,d 0x41e947782018cd1b2388e125064a409714124c00a,d 0x13114406184c9044c731f8d41a5e10231625e0b88b1ea6ad2cc2ecc04044a8160e2281611bf060de0421834840eb98443e124c0b852551aa019c75e7124c00e,d 0x28128838845b009f25836095900d777e0d4261a0804994ab0091830772d124c00d,d 0x20d061cf0a18e09bf8c4dd8028d62f518017e7402835302e14990327c12a28148f0992b962b06c6834c8088c89eebd490c28b20e08080450e9544032671d79c408e8c00e3722950040f,d 0x1ef04c285c87b6c144a0ba705e900411b50291d16ce2772d124c00b,d 0x123958a4e6c0273c42b6a227af034f0c5a008,d 0x8044c260d9493f872f88f00950d94f922fad1ce74682a84c56850fd982d23250500ca40dec0282203239e470caaa9f41c0a118355c5e120b9a6218881c490da5afc349a039f60c,d 0x62bb309aad0c772d124c008,d 0x62bb309aad0c772d124c008,d 0x995144a662483848fb87d12382d804e001781c489bd2b9946c4a09efceaf81f4a9a008,d 0x80a5a420107c46031188d335817ab158ac0dab2940d33050e5ee10054a4e60e2484091595f2d47e00b1c3cfd1c1203e0627010fc01220a4c4180fe0d060d8b10c68203a07dcc353b22d76c00ebb491851316133e8a5c31254d608109a5443839f608]
def ordinary20 : List Nat := [d 0x26545104600d178188a190f81a525b0fb30ca6207ac1d61f3d06e64161027c84bb5793c2066b88cc20bc2907d602f26d1c77034f0c47322,d 0x100b89d6756513466f50d028262009a7ca5122384840763701ff244032d5c8043587c10180107da42a940e0eb84c928662560484455a6198a67a8b1804c28550d0ff222115ddc941b1207a486f1dd244c64a58063f490d52e18928b0f8881900cb8a808190b4ea18179b16940,d 0x81006d80b898304614820a25101848665c60c780542030d88aa12280422a30e0801409800b0240e25ee03e3a69b6e20180dd609e635685d5e082994d36040d8763c1422ee87e2114ffd07d32e7d83e0dea0ca6410a505c62065204294352a0b04067351cc061908bf02285038a88f63380445c121709c5c53308817c2e315cc5527459b01e510f824250a1109c281e75029140e0386bda981a8a1461504832ace7170d0e4791507d843f0c81c34044a010c5580e06cd8172b03617f92c8846c45188584f140a1271575052f36236168d09740,d 0x18a86e9c147781864380484930e746a74e2772d124c00d,d 0x315d9bd422dbb306db2b2418291ce5b784c329714124c008,d 0x2161a0fca2077a17c06082502826243f80486d2094441a661842845824900018137110c740837b44322b0a038f01fb581c1e5b19850b81d1a91448792417010161424c14560c06e34101d05e700a,d 0x2a85100024363a0455a784b09982047b992140e709210ed649000122704023142326e3530e746a74e2772d124c00f,d 0x2010b06c62075902cd06e2a1489e6415bc05b688790d7c110f8d176123d2a90c1d01dd17d0206922758d50054b83d03954ec11fd994421cc809daa0716b18b607318292c36094a07e64032d43032e81d87e80350b060069fdac8a072581c79280f058c21484a7c700111004e003114307c0d27bb04d6e1890c02182b8d825281f991ea160a1283a1229075bc25098a177673921c1a24cfae8361c1d81a43f2,d 0x4c4308887c40760c273c42b6a227af034f0c5a00e,d 0xba0e6161ad6082850f0486a147e4cc3fd42fe41ae1f1ed68d606291707e1130d098cc70598ccd6e3381a48bda4749a00a,d 0x21e0d9493f06090a2381c1531bb86a3587d8dc7069982a5f2c24d1a176d818a60812a7ca60a290d8477514c081b90ba198841226c309a064585ae8780744c1c408e8542ce54a89c2829229500409,d 0xd1024951004c6c1216aad0c772d124c009,d 0x62a3f30845b6694e8e01a772d124c008,d 0xa744c1c2c010d8aa14db40afe01404310106edc664fa505164141f18a4d23bd938d28f5f86c2343168537c2219871aa1f0696cc80d4d8a803850b0505e01cc2445b2a21dd938462e18c4a0e078540809018ae16210709515763184c86100b328281d0a3e07d2a030816c9966a882911028941847638149740,d 0x2100ee58201dcb0606207021ac3e100f83934180e73cb18c2f8386207fb4785e042c8cc26f120f84276d14904a2ba11820519b0884eda051e81c28c4190e012db02c4c66871a8b0e238080f84c90f21583b737e2a41415071c05b00b3052aa0dcdfe0501920c18cb6606e6c1dcf3d0f402131b1e04b0f0d36adc0a070c0bc1431074a0260d045ae454e80c1016ac9483ed24982818331a8711c015f8b4b8558508814a49a08115bc042a87c26025444c1a1294c1d24100812280b6905221c4d568ac7c190f4b62234028621a139b80f900c0407cad670951e5208ae855db1684d260114458263d00ea88622e20003229350ccdfc84107c36f608cf406229717228080101864161aa0c1d140583c49850a0447e7bc2c9c2628360fc30bb1a036c43a41940482f68c79ee6a032d7224a028967322,d 0x3a049a341b12fd5c90c772d124c00e,d 0x207ed054f21a4982b5e47c312375d9030b4543458214170c641083825097d306670f804e81f0b845ae332e050f33e2d8b00636c68040401259564d2701c9de02540079aae312a69301b111e7de5d02860741b55044e8050915c321d0e98ec006bff9d69c3,d 0x20346138ac092b0c8642809069a2cc033af03207cd5c76ef7a3a67008,d 0xd13ac2d3a5c90c772d124c008,d 0x1018f1b4fd178d8c612562b158140c495946409b002e0c598943a2d1608c300c2e10c140f1e0110a3f10cdc365006194162a0f20c2c1c45028300c39978144a0d8750669a60083d0c47094ad98140484e353b020f83ebc0fc460e1804c3c07138446b1501852041b0d0112001298808b3a34bb43b3ca922cadd6588e084351d044681490010c5470a4d0ac091180ddc037714806eec3878b8920d3102c80070e28c1b0e258141323044682681078b81d06924160448018608009de070db030e3305012a2c10310d844282c941bdfa2d1a12c040a,d 0x83c2a7f1a858fe254d820dc34238a83e179daad0c772d124c00d,d 0x1f61497e19308215c366aa7484772d124c009,d 0x83ce6119982819e6fd0282c35030c2f6351a86cde0a6c956de14828fc529714124c00a,d 0x1008fce23006b4cd4b30a4783a5910080408c0169c47ab28acddaa1b307046171aa346c45038904a560d07a381f1d72cb8f4093969c3a04094acd44e0580c8e5bd8094d82f8724a100c30cfc4512018905c04058509305158a4101d05e700f,d 0x201090cd64160e034d61f06c10dc340d8c5526716118d9e20a0a452320488c04061a87bd44f0e39cc3f30e91bba3a0c1001530ecab40e5e2580cb3fd5c6200dc7596143be00e84c8ec70398836521b08eea0a4b0cdcc15d38d03611088a9aa541682c3cbc12858f6508a034499f5d3ba73f2,d 0x4021056080d8105e058ec6a8b300a040051153e128106d581915854918d2a850301618954bc76b3800743c4a880e867398812217000490ff1088379818378db28051294bd70603aad922314062d80c23e106680550f096252b00878550d978506ca66bec5c8048742cde09190da0f461b0292e0b10fd46d70868409f7f8847618b98215cf4b33dbee01620c830700097b3e382d81812232f04ed60d190e0e2000e8216e11068ff8c3f76fa0ac9f2e11458fd4600c3ca31f81404040680c3d780680d9a0a179b188be134f9b0670f9a428613b558da0f0ab0064912c0d0364a14ac0026c060cc78a910916a414065442c4a0a04506bc12842e01903adf4217401a920088985c0cb50e03400623791ed621360322c31068fe206f0ce78940a0c524040f,d 0x203b227c24951000084991692cec1c57a2400121386cb6142a870f8170b6e00212384a456918e0588b9a310505ac03b119d41c32638920b0c839f60a,d 0x18aa9036b90e163b6c0fd5c90c772d1258a00,d 0x1a29140e3c37079fa1c23069a2cc033af03207cd5c76ef7a3a67009,d 0xf54844a0d824255b0f84c66202c04dec170ddcfc6693909d1c1938fe0329714124c008,d 0xd13ac2d3a5c90c772d124c008,d 0x18a89886e61a849944b30bc4e2772d124c00b,d 0x2811f9c4d6020f63d6a0f5171d7444640981c64162904ae629018400c1d05fee073c0a4741b7816d0e5e3f4e854118c941388b0b5d0f01d71870415e0f8eb2cef0ae6634101d05e700f,d 0xa060d3303214e01713081d0113a5c90c772d1258a02,d 0x80c44360991aa8ad75248ac0c510c8841167a9b1e136486ca21cd93a076181f8bc2a4730ba03e173d06d1808190b4c3157b3842fa6384a5f84b2e2c81032069c82cde0d0588bcc15a5582e1080363acb57038606e0c24dbc1a0b8ec1a511604c1a6b032d439f84382948c90186452c80e26414462287c25c639068a048008a0354b8624b98362305c0ec6b21716940,d 0x551540b8219d6785089df8b04018f2357110c8e125064a4097141258a02,d 0x315098af7a0e180a8541f45991644e498292a0acd8495b1d2122400aa7cd5c76ef7a3a5bf22,d 0x62a140b938145811028387c518601e6b0fae86a17042fc5211080608a66042157c1b57b1c160709a005f770b9d8881920a3c603d8e8742f170d0fbc825459f43cef7a3a6700a,d 0x62aa40dafc8e121b045ae694e8e01a772d124c00b,d 0x344c39186b81509b440772d124c00a]
def ordinary21 : List Nat := [d 0x21e0d9493f79b704c5480c38481046149a62c6110080841c100483a122f8342a681501cc60a1159c6a041f91a4e25064b42c6305fabb444102b20e64088108e1134028ae360e686201610dc024145cadc4ce422858287214390c825002e428290f91050932a88d1f6ec209df60f,d 0x1fe030e612150a8682fc8070ac1a021ac3e814d0f4d25949022ee4b438ac844e26d1c77034f0c5a00f,d 0xa2c26464a2b5d4d5487bd30e746805880e0780c365304350280938adf6a010e8e825c6397a251bb3268c7c2309171f60d,d 0x353569e549e4c5a0930e746a74e2772d124c008,d 0x1078f05331cc03406cd09a2cc8d199819d9e40e641ae3a7896e4e8b3ebe0145823ba6700c,d 0x70e30e023415bd09261ce8d3c9e83a2cba87cfc10838a80e232704862141a81d24440322c2d743c393e0a71f89df60c,d 0x1ea90895334918ce82770aad0c772d124c008,d 0x810065e06144020d3996c54291481cc8c8053341018720c810518dbf8062f11820f4030946d18f70b0306d45048283c3b0e964f216372b83723fb01118000484c102d1e021320725caba62b8328c90412059c000c09318381631b3d4c212a218ef342b0682eba073688c06179164eca20a1402116b8193413133e851845515c92061a894e01e4097897f2,d 0x83d28ad7529c10080346170e0040b4f82b48886409714124c00a]
def ordinaryCells := ordinary0 ++ ordinary1 ++ ordinary2 ++ ordinary3 ++ ordinary4 ++ ordinary5 ++ ordinary6 ++ ordinary7 ++ ordinary8 ++ ordinary9 ++ ordinary10 ++ ordinary11 ++ ordinary12 ++ ordinary13 ++ ordinary14 ++ ordinary15 ++ ordinary16 ++ ordinary17 ++ ordinary18 ++ ordinary19 ++ ordinary20 ++ ordinary21
def sixHoles0 : List Nat := [d 0x1079442a2b288080c170838ce05823bdc21048de0c86a40d9c4010f3d0d4545703c24144216ee8ecd90228826205ad905297141258a07,d 0xa04a2510009450453c85112563d0d532182281410b61c1f8780423865276964228d047c8954700d3521c8e1d8c988480a4707c03f90a154acbe0dc25c2350db4c2897141258a06,d 0x203240e82025af02ca10f2894400532b14c1053047043a470c8d0104253628ec630e00024360993c206310814221c247b4c8113c5d0224d321b425a80f0361dc606c382cbb1210cb0220c1081c3106854d0612b232161009a41e2954884440301b0001c910899d221f042ec3eae0900ca09a13b849018e0c196a7abe9847636041b322658e1884a0e699d414224ea45828203310273a32a4c0ea10d8b4161fc743829852fa38ac1d31368a4191585832d50c2d5381ca91521c5c1a820359a023344603890a8ca4a0b85a64afc52607a0a088aca2514287408620e8f1906c8cf04a46534a3c27da33c6cb0e506146a82d60965740b1380c4c2e2e3d94cc1020380e1a17383820d07c4c822f16c32fc030f10430112bc78641621828222d0a8d8622b0c2d8625e2784086731686482d2154608412901c89bbc0b10f72dd3cac0303f028c8847a0d8f674070d6a4f078c20903e251549c00310c967b7912e3705055afc3db60a17bcc5a73230443e674a7202e31258808c6331be83569c796396201f8807e054dbc92657168362c2949095320670908d81d1907040000d1d00e55068d46629798461e3fc568c32130f0041a0c8d86db30711018058622940cc1c7698c4a18cc020b8180dd74036510050b264640c891890c1150c034382c3768229a43e180200c8a064d9a5801d1303e1c5a63094000e65804043a0220d581e073dc8829031170a070a2b03c2721d95d421030c2b404378ec0e14a1595b4320b0840a0f122100609,d 0x41eb3098b0a01c2b2ecfe0862115041e141060c3306a498e2b49850306c1346c90410c038be480397a2cc61a8eda61c09a92085e79731cc58389a9801302bda3ac705b7504074e080d4590c1184a1210844ce941623246110e0001c420696c30890e244c21b0e0701a4f0796c54197186cc61af6a60222d529e00f2c6e6f92f3c490010e3a0c8d210e8,d 0x994108525330308c06c5dc28e4126ec42b0a8241c38d53e9397b418aefa8a14839235a0b06d72124d85cae044c8381e5a05a78066e05aa4720b410340608,d 0x20f39aa9882512ad4622d051ac2401258a5ea1a1304fec1f0da49e812136cc0e1a091920e222c81c533e090e9c8dc1c0b4c4240392014af0e001d8a10a3ac795514814e8cd3e110c4260ba0c1c5f0c365ba3c0b895e611630d4367a5515813097085c2062b08c00222138d41c9c040804a8b3ea78066e038dc0a0804078641d5481d4261178d8001dab6ec3556138485c181fd903e16a917972ae1101918289687422781129c7e06190c95c3610378286e0589820210298410851b554242a034c36a2a1a3fa4c4218104844a119d828360e14858383a01c6afe78802601c11f8c24363607426cf0810c025e0909820210282884071a858e43b0c87836250e1096e252c43c263b19869591ec83ebf6648392c3c3a89460fd8314a080d2386914fe08289ad181315048840d21841acb058fe1661b0e16068c908a701053878c81212208e030ad2407822fa0d3b4e026641c02274090953264144501614111f82c5c080610a2a4ea26c2117e0f82ec20ae42fc113a448301c390ccb8c80e9d4fe501310cac1c1ab259213110483acb2ba340e4b2e022c868f532c02960da2c2c240d6a04cb806170324d3100c328d036bc34ad1b04a0891,d 0xd101a58149704a26128bed41d2387cea3b3d0216200141a86c146e27c641d0a28ce06293608d6b11188050b1140b458142a88c6b6d0d82084e5c2874d4472505064310caf836312b8ccc412cb9a4368f00108274b320403c0adb0ad9c75e712498a8,d 0x48e8a401b01c6321858ff83229180b3b25f743736043241016198368412074a45487478c456e898834ac6f0b8c43234250140296070c8ac1e0c9887765c1c14df070f8802cc71688d0bf51105c7a4a098f5ba06191aaa8192094c3a2b18022166e05d7077020e27c60612581d82043895c0c2f26e2042060520490de09107e66c1890c7a0a10330646c229d476e51e878dded0fac19c75e71249891,d 0xc041c30090058e0a830441ad6008e06abe1aa6428db888b4960ac680650380c06c3ed80a6114c2c61ed0241f009104861390804027879aca60847bbc881937848841315824183d33a8801872805db6064d0485a0a0a859521b4586064d40693c201c098cd0e1d970a0806d630c86237229500609,d 0xc0698d86e812aa42068f3cc596f05828081e93c22506510438ba0586eb23209c10bc567b8ec4a58040a0b63325360dcce0bbf4f00e2bffc4a0f127d966d81d905142c0da54ce36090b48215782d6648f004440e3f028bc1a003176174424913904201810bd6131a848dc065aea8c70d318f80c303f894a4122fa54646b09190aa4a02d042e1c17bccf225118540544191081a530489dc28e368981a2f091e426470713cc61f19a1c16142d02df00a45018a6af0e84cb3c432ba5bea8,d 0x100914df121914407f81ab7028342207c6687efb243800068d410b9387e01a4f56894dcf34d8349a1e210887cd8459a858121b1aa5b3b36b84340f1205b0448250147a5cbf01c8a1225200259a2a071ce5f4705c4032f78a83233008d48887058d4517c1e81c2278723cc7612396302c5024144674308b443e16816bc02ec08a8436ff1e02084572184c28799a65b6c2b071c3ca201004c202116819f55c0fd400609,d 0xc16aaec2516c6bc66e02086450d04d6555350f07c743499de82900850941b58850f38331dded085058cc2c161087882037e3fc02580286bd443020384a0f1202ae9300d89c821a0224036ff1584c1b1b941140e1c6206d8f650f88d8f1f3a88494050e9100c53b1136e228f7224240d07a04195129868201f0f5c6941805cc43ee5448541c6a2381804cd0b0788200192ec0c45230c81868100f46c1302960b6cd0d8704aee1886698ae0f5e01a036683830040680d9abbab0004aee1881814061f8d02d4ad5041581abf13546000988000503200450f339421c864689e0ce87b78b98047071981a565a9144a138b05c9a0b1304056236f0687e81130687e6228869261515a2400b60a05c8e450591416070e9a8e6c4098581e4433818701c09d387e27b380c320401888f2140d8bc22cf530b80c8d1b42284078e0641c311f13778132ca189c0714158a616348040032dc5c056a83282d0eb53818828142e0982016a53b4202592845066c0484c756223638206201849bd522809848501e87c2a6803954221a50820a512ca86c90073c1fdbfae,d 0x406081683478a3ec288276d85594f43c1f8604d685b86338132314402910508138424b1544a585844416631304026b21a904ec1822cb00a1b1186cd609077bce44142f9ae04b050f420c80b2bc366e03024fa2a0c070940a0da2cd97976fa0104f06e842e8009d735ae8,d 0xd14a2851a04cb206310388291410f9385837014469c4b0f08e12188d022678b019960a363c48a20d10ec3a030f1704b622e0007541b0045fa15479b817701d05054330f128cf18098443c0a2419c3e51162c7c6080d81820682a84c3c5c02460260d4c2e0c8a31811c241d129bc1a722080d161309116b4153280468762909f5c2431b3c5c073314b595f128b46947e71258a09,d 0x571ed85034a26b54954e2d921828300ca10b4338f2294467bd94f917618659fec2080107cfe122aaf83a722a84468172c07c0c922b4c819320b10c4441280482cf3288f02e6b0f88cb0e8098f02e0106d0846587404e361b3801803790317e6d8b048202df10466226690f8415813839a014ca086bc02221a38886a5218010452080fc0e11068fd8e200af5862c6188640b1d4ad0d8236098f808870806094050b914ea180d9c86a0750a34145b490002618059c4340a178648d0d0b0501ad220b0d1889c29c8308b1da4c89d30f09c1847198ecc9a32ab68400021254362f362d00608,d 0x40278fb0b064f06d4b9e6210c838afe0960cc52117f9cc265714848f425147a9340a2fa281635239b82443be8704d6895b000cca654942e10a5037461217958310e4001a265c1fd74580d8dd703016448a1b4da2b828480a113500622880be503b4a85c1a2460ae62831cf8c100130b1ff2c214b559ce28086a8201b2b758628947194c22c041985a2f3d034bcc20e22400324282c42052c18820171682c082b28800308b2c01464280715e546110228462e1e95184420e9f0383506f98662b1789c36893f0583692270282a1c3d048101a1a07406bb0a20c4a830bdd81a58031bc3e7c090901422d50941c0f480387028a3058681e821ccac283e0a42a65099a3d22906e480c7620c9420251407428f81f0ea2c062905c361a2c87c40710c5240609,d 0x103f68781b800882c280807814155b000621ec784c36527e9c4341a9f830e66f4004aaa2007959fe4a2b8b41b02110d03e080c1086a7f104b8aa45341b8781819070e020479137a5703882241d1d12eda1a7502d3dfc068c47d2a0a07ea038,d 0x104914140eb60312811ff0704c553a0443c99f218c77b03e0a4568500abd6e172b2b0021c0b6dfc21d1600d8e790b0d0cec17188c22cd051f3a71e24104800ba582814011925414b8c43cd3a5128832a82c0618a6c2c48a14680a03d8ca26b041cf621e148b82043711e02e2022cbe688a20b9cbd41108499a362812d7c7109aa8ae490085af61425aa8aa1b09b1c16010a1e4362f0e2fc3c3e5485c2214409789638,d 0x805986f1ad64120eb50b4797b379a40c24110483c225a945120e350b0e426608e846f2140c4506a0f048764d2fd48286739880480a298d44aed2506d0a3c518610bb50f00444341ee6826b3058d8607f06d502e7c2182864420915c0e28ec23010b93e8a8c62885028a2cb088481c300c85c700e550689a4d26ce95413239a8e61100937800a4d134f21c2b0255c4327bacda140c04396e508b3d642307024823037031201384a389eeb9899d67f35884426f6368bc9a33608102c63330481c5f450063e11f28702d562181c523359034a21f71873f034098cc3e250d9056a853a060d54d1a0296e764d0ec30321c025541198354761808070400c3984e825f050d834a00d8bc5809138207a3d02bdb741010887ba142a93dd66609307d2dc0c34d7e54c2838dd27077ac25431b2e8461bae818702f141404e572502a9014871285eb204020661e0bb1c4a2d0c8d21091,d 0x4c4152985383fb21845463f038c4666c5311c1c639e8bd31e400835cc5823e685ccf1729843dd0d9addbcba4aa443e1191143a670015cf21109c180e230d86c8a730415ccf2a1f7e928fa11fd0047f0907450f21298428967f9280e70fd0b24cd10b95e1a52a897c34279b99500136705096216188828ea0a0d81d4e368604afc0c8ad9c75e7101013d0dc003a91,d 0x1079440c38800655a94f2860840e659e5b4b100020f2f2b4a8cbc576d3f82e08490fc02aa258782433468b42a67cd1481442d2aa43e75252a7fe723f85cb03c1f710d06a0a96447192581c258d4c39cc220e395437b8320ac2897141258a08,d 0xa2c26464a4cee020a30a1893e101d91c3a87a3c000d488283d1431998101c2d9e414ae6c01c6a1e071ab0c2808a1c74764591476ac2c8896fa10ba002401770c4543f2e2d00608,d 0x80782bf1a8041ef40e25414701517032ed12958642f07418f3231073c24013d048e21276894ac0c198d4022361788b8430ac40241e1410c10180380500a9149d03c21069445835070c8701154819240808b603e5f0d2e82f5fbcdece46805070f06108b701092040306d232b8ad764142914262a118d4406b06ac1341f1e12c320e898648b7d3481c7a00412eab3410e8598c9603b704421299225566a50840a161e9f050120d0587fa49292020951b089ba360c0802a2583084304338ddd840e2f962128a0b80ff226608cc66671608c369c65bac3f3d0e1f02d56d181bd61a1f0b587be3d0a811af1a87e52a9108144cd12d878241f00b8ca6a77f08c502c118346a742285c222c41860e2113e04494160b1c825100d2ca357bc00bc0c35cf868e41202240441c0b18c52123f834784b0f87e0a0b15294ec962e044e43b3e89450de1284c510e2e43abb1e18880a48906ce4060f,d 0x24704144001c64b8c70200b424441f2b0080ea3003d87d9ba58047a056c064782d8285039906ba08821c0b0813e1cbcaa822781497847759205a069e188e40608,d 0x4064608880a26bf5e94b2011e8b0442d070941c7a042d8245920844284b0c8a40f59520c01836102e4300e3781ce40451000d81b17874cf1615860de21fc9f052e057a241c5b13b9c46c75085d12b70c0f0656e3a8508a01088ac2aecd48b7d3fb12a3c40b921128361a1895025c639090cc072580424200a0f442c3360982d0c538588632448486a122e2d00609,d 0x4622c5206e461361238fedc0a860a41625152585ced0ad6e112d86018a2001c5556b16860623ecac703269058a39a728e0483d5a0a91c303237964b8a1bb020de064909ca4272942838b6091714600232098c52096a4681244af050e482904a6169066518c42104c1c3f09208a4112d8dc161b0c1f0e40a7f110ce3311834d4000cbd406209834c382f0b8883c3e2c960541d158a0bc25100026e890e2bcce1a0fba4364228025b80e38851b0b22303864910398836161004426fa0d028e04a102ed9a3013844cc0c8b029dc356382c342b5411df8170a051a331100003a3aa519c78233a1d00c100a0fb5211330886270030ec3e284fd59141208248ec080c4c1a60d189e440bf08998fc0d1f8890e3b3e59c620d1fac6c52b0b85c8c95dc3b8e001069c470140e89436255d8c432142161c30076b0a000280e0cc5a0b031e03c14069481a4813298f369311c2f4321417c1c31dcf1066011105830185dfa4223e3a0d07ebe06b540062190c65071899a656d219df819db2cc7c95b22410434ad4482c0e550b071489903370351a0d614be6428391f03e950e4060f,d 0x112df6506d5b9cd7423118e004360738886da0881032111f00464ae117203dd37005450a2190346a1456a944ca60bbd8201686855e03063008783ebc0c812181e7203827992000c09190c8120c13a94342ef68b9302e73da6acf22b031202a1a02804790d8086dcb348f8b258009c0a9d4197346a0d39141ce2e0b950a3055cab95c22108d81e582e030ba070b0595d199d8a01cca92a604cd108844243d6e9a042e63b2980a282c020263bda32429100a24bb2622bb217c4206a6ed5150a46a26228b018488c16e541d635b894000f40d8d6e6a0b1281c0f0a971207ffa8444163048036ede8a04086670a8cc1a437e7f2c61931870a20e180d250d30203864820f034a2b30a2cdfc0836024222e082645c10079c05d25177b45c98550ba4a2ef68b9302e170d05c2e038b82078c201c5c103c2bc5c2e038b8200f22540286e030901a32488840c72396302c50241fdda163f828059e09bd832a5098d426332c8483835cb07ea0a8,d 0x2472b0be383e0892cca10e5988d42c4ca340e55005a0027c0b894ad0b3c8943a51008548a071e0007412afa5448100c0b930120e00194101784854125d0d01a426705d1511008c8365e0b889c08f428746ab01c310041e2689eb20a58c917b480c34f781d23ba5bf78,d 0x8080e161a4a433710d9aa9a34890e8080d3b1c83d1e8424113d851000a0252b4f4b01e0a4dc2c28c287426f6251280a062880132761866c3bb2098488285038a8ec1c3f16428610e04c244d2694c4c2c760446a3d1e94c261d1e8349a3d094085e1d8a05d880200a64586c208380e590a03644328f850fe1c16bb05d9b170f4c62e2187dd8dc2f051726a0a8d82c4b6007726700bac07e4129847ca4d10bd4a012560645a6eab136ac4d082482a36380204a7c26990781c4705c120e048381e5b042d42c190c0200e1c0e178363c023b039c75481c62262a8ed006f009d5b6070907ca07122c6c004803ebdca312a84c423f82850504a0537824a50699058325f00c22ad7a03544136e12032040701864e231841afb91f040f011081e15e13158512e0c1b020d81b2988f860d38859041408870005309afc8c1a3c2f090337c28c2a12390484d89220a4581ba9199ac1e0d4df96320e068aaae068fdfa6a020267405d30502931479b05e0e2b83c72e8,d 0x4083fee24440560e1d0fee544836522d43860a17a12944d6322880de6187c6e12a110f09d1cc211860181523bbed24108bfc32dc0d15e6e1330914b84f2095a522a46cec08a21805c556609854b2ff1985c9f0d71b7017f3010d95c9606acc103d083203a730404e9c03319e00ead0f09c29b207538203a0db0c301c3a93430e221a90021c4f908401351145d81110063a21a092b52812db0112811088982464034da1812e00605e060507ee8eb52869c06e3e0a435ac820f05a211505c601b4f8c068ba258295e1311171a2a1050463214159c052131e0ad9c170392caadc0588062201d99c5816251147af91d9b8dc072a7363f732b6d5b0076e0d037b813b8556010b12df357072681415068bc22252c230e4111f850284040060a407ee035ac235f02178f01a9fe09ab,d 0x11386cd61208cc11608318b4ff680b1440e203717008b34b02845f12b85ce86e6d038300c6e848540d19034ae0a99070f51a011a3649159034ec08120389621058641c02487f840313806018687799414328882c431c16da4f2163f85a78070d0393427170705c4dda5a2d8000482082121999e369a30b6912123c8a27a43e58cac234282b7ec0128091d60758338100c018a40c47038fc201812064561583154ce06121c8e85f4f8e0461b5d35860d67353474b10b6670cb10d9b1626f068fc5c414d888ca6e5982f3225af02a64930504c665f068001c4b0d140381099058c22720a1623fe6df99ea14861542c36e3cfc701b19030e6201c074261e1a81fe25823cc40e140f9649e10218a922011105c126c0b822b0131d2a40e59d80447a6119108fd6dd215ddc032e1063432488601e730b10c7abbb684062100be90c81420851f03ed3940ae950f9500608,d 0x3539981c52420899868205f1aaa82c2587c3e130c87c5469a888cad4c0b064fe8d02166b22a13299812f2d1249891,d 0x81c9e4f9d0624aca32208ec15318105626026c81ccb040a0246b644a0306a1e094ac0d8d0c136111a1a86c4a0a1140e66062880053338e82e1d8d802178a03114966e1641842292c0a80edc100a28480192dc76071dcad4a431521c845344a1410d209e30441620b902e1b350b036281e3787c0e2199d2868310743a260b0a09a1c2b364940abb820a215194d90179080742e5b3211c0c1e1280db083139a82cdea58289041088688667e601caa1a64869e4514801c025f01b614aac0b32c4c10199e1940f6589820333c3284c100f18c2017161f03c450b8b843ed2c84c94d8136d94c0108abc1c09638ee32455301cc41d090681a78022cd6c0069b501c9c079634e9c079603e965ab4844c0598b528120f99c2a682a83544146c9e596573c8302a68021640c7c2a020de072a1600237c01081c0f23928b8dd1e0aca40c510c01b161484406cd890c4445c1303971a80d26034271393d9e4f679f04d3a0b99414220d0484e70668f63c0e4890c504112d3d3405019c0307d14a023e0e0c1b024171a2242acb0d858860a1689b360e2281c26fa4d1059502d25706752022cc256f3e30408121f04adef21dbe8384a1501c7e13ed948e61143a4c15af0909dc24bb8304d0f9018a01cec4dabc8819e306c2c83069b4d60c0cae44ae90187842dd0f57c2213160c3f0231d86823bf2e2482a041314926550791c2c297004995020d11f099e651340e2acda281647149344ae43d32418650385aa5043b0944f55209180eb7d085ecad23d2dc4b8046058dc07149704a162582826870514cc336450f052690f005ac7e06a4a600d8d94b84591a0515428350f0548d10814940a0c47020780bc100609,d 0xd150a4503cb0a34d0923cbc2f0ab35b80b3cb986428022503c06228b026238fb2c68272f46876011310f722d5f8658c58042646c00071083a2b09078326903844201b040b6ee7cc9c984297141258a09,d 0x100899ba1e9f2d41b68955b82c5c021ac088c113492c6f3609abe38b88705c6931b3c5c2e5301cdc1711074e7591d8a48f8486065283e1d1380c830da2c14020223814207f37070af11844bc08cd8083c4d14ee47dbf052d89c1e038a90014043e101b5008c81c0f0188826a602a440c201004eb23206a98146a16324071c643541a241297c946101960821b218b8423484068480a3e9044806012cc171017ac07000188d050200488018d5038829443711e02e0101018404f8701c340e20ae8441e9e9290891,d 0xaa0a2010c233b80d2bb088614ab05c978617da83a470fc5cd80ca89142d312f874c445105f7e2111f128b6051d875457d8df40ec4505bd51de1f10ac91581e8ad9c75e712498a8,d 0x81cb007481404e1b358329b95168b186951d5f006351a8fc56e423e9c28230887c2e44be4245e694efbc5527459f5f13f85ba5bfae,d 0x83d282d000afbe34068ca0ca3de8640e54088a0635e00860a01c4916040cefba7484772d1258a07,d 0x878c2231c464aa031128444068a0391832588515c4a5ce143a13288e84113430742633312317225178ec3a16c79f82c140f4b8b81a904fc6a147c85d7e2e1704c003a0a044f832831941687039aa36083605c40182123c622e0ba708c076d0759022be359bc8c06e60de0d482bf06223c858e8115c838be2406c505a8b1108bc00e0c22dae2f5980c54b009005541b3600c50129778c243e11bb8e4128502a1f6e1296c342f140546618e301c2662dd89c10160d8cd6e3d098b046123988c40bf48038dfc90f0281ce0a78217e5b17afc0d415d819b45300048f22fb80185b351f0184057038a45653000c42220ec81c88f5290c3fe0617844288f370780319089d0140e12b58b629199c419423481c966f28105187514ca8281d960b06379008fc456dd2202c6521984494340f859bc12199e438253083066f50e9500621058fc82bffa2dc4aee1aafdf806168347812d44fc8412b986cd6020f6a21818320face231e86428611f970d604019660e7d0a0681c411185846b9069116a48269907c3e3111416710d069944d080c44a163dc7c2ce4871285e04510602c4b0fce40609,d 0xa744e1b5709cb11b0918828828f1082c87223d7682939065aa12198a422ac1082c2413110485eca081e1a32c32b0026c2081480c2d0e8b198257706010f40d068341a0d148ca0b308b0f8113a02cc60b1086022627896fcc65bc814700e04838cddc5005036bf0d92827bf061a1444206b580242096909a070a0893c022e85c222d66c8b9e1c6607864be088af0a210905dcca08b074940a179a43a084c8500c353fc100609]
def sixHoles1 : List Nat := [d 0x40646088810a230414420670a9a1906a0204c546e008949f554c023a0570503144da09afc2063319342fd17d339f81902a7d182d05d496a382c08c1e810a1c07c8c7694064e735824110b3e010266f568d4ce7301150229c2139c3426642bc37140503b42f50abc01d0439ac064280b20c82030f8583a7c56984000cd7348523a0a2844408360247e62a60a02d450b1284e3d7110d04be251f04ca9ac88ca6231718ac24e1486d6e42091941679099148d3c3205040351406a970c4946c5a22008bc23410587ea1ae,d 0x57c130d06ac89f1c1a9041b1284c241f0f8b485791a0a01b167a868d84378856a418128411fbc450a4540e4d1600a235c8393808550f83e1d00208b2b90b11842060f850305f0e8acc8061d8834a510fa30141c71872c21801078d40442ff80623050241c090765808621da1c261a178a4bc1b16a9010b10e068ca061c09482150b0488a0712d0e0a0d00048b04e5730ac66f1f0474c0d123fc581341d246a140d89c88322891422353e0501a150f04c2ce5330299a0a40ba1961b3eac8a608cc0b426360d0b7c22722048a4100b529581a16a50266148008021308529f82a0fbe1945b0080018420004c2011240b89a2e138b8a62a03846660a0d87428551718824a711a0db705058181e0c1b0787e3dcd189961384a3874351f970c6250703c2a82838882e560e96452470c32cb20725da41e5b06c58475b08b1c3e632205a5826758402d522ba783a941aa2816cf242601c41040bc32011e864bd5c370a8841c1e98829e914a54203a09074ac121e4811a411682c24040ee107a1ebc8840609,d 0x40623ec7ad629c0e4a5749c0e0325a16dbfb440383b11022c6230145a1226ec07e3d03877ecb3069cece900894528dd329546acb17104185100b082a3206ac0382310144380d4a011043e5804bfce0659998683088d1160c39848222a20adb63451e9784a203e06c20046686c8a4d20b0ca61c3182c9b974381cecbe1e8a8c961270d8d9711b054a69f0d170302f3fc3c301e208344fc2b55904056168c45a2c118885609bd094c21408928363b111b2644820960308c138456a460808424ef0cc28483586064dc340a044f8354e8c002180f07c36136d024301e0f86c2612707424e5f0a1ca68c0140981e2406990463b565af6c2b1796f60091d8396838,d 0x3a0ad8840f891383b1b430804cb229b32ad0c772d1258a0d,d 0x10087722b3099102426508f4325f450205bd026dfad41c5786d2a36092b5e8ad0088c6a808891c58178b94a148e4107cb7434d8a9803b11b308dc6397a010421a8daad5cdb0ac38243aa10060f,d 0x20d06170580d85089b00725870b0062d8548e3c0bc5d71889914828dd3fb8e2408cd36e84201c1c68c2f0c0807e3306acd756f63bf4de215aa27ae5a05be07c061c06b3ac1,d 0xa04d6bf1584f0b6a0a0d0361d1aa24352368fb8e8691f5e2764f31898201f0f848821d160403d373e28c2a181906084933488886c33844c0819033defa503c1037c97141258a07,d 0x8047e06288c0673f0e068141c4888118890950c3edc0e874a5421000298451501428b9d2971462f2e4f82423760705016a2c2c831405894000c410a40c24ee86cdc181fc0b0031afd30a06a480a8543412c48dc1e0a464cc9f04908011908bf4350719879fe010a1c4223a0b34d166e1a06c3abf0c8583305191d98f5a0b9482879212aab8ff240a40c8c3500153c80f94048440303c003a0a0505a1708ca85a171286c3b83935ec8c182717028be0da0ce4753212850930515a1614bbda8a4101d05dbe38,d 0x1018a6923b0904e9a0b33878ce2c1188cbc1d3a88c601f34839d81332829a6e450b2436832c9c4000e0c108344e308446a3b9b8b046c7050c4661726e904eca2109d94276540976a5560587e19178782c16be4d52008360008a7417a0010070e2e78e084e1788620489583a8961845e4280ea7f0ebec044415c7608e8ac020f86cde2172f3c0032128701a5604c24440a7888c3a352cc9c063a0a31d04073e041da10128a077342c18e8214871285e5577096001874ce40609,d 0x202e64942e2e0b0b81a4b178cd640b38a141643718244e117e3f43026718312823324401a3f399b47a7f0501ca4c95bb583026098e81e0c198241c3f20a44026c0d8a0956d0807458260986824577ab6812911f0184e7003098ae6310815762d7b13c1e440d6a09a2406bd89e63c283c481b61909a433103d89e630bb308e182b834dc626f06a8220391e4a36c7895cb9890804820182b6c020130804c0a081e828121c168889a0b068900e2e240394c3e2a004ce3c0224003001d05c069c6608c6a120693d5a1f3282cf2dc70920fe0a03848467c0a010b2060f899c426533884c2e032353ab81b0bdf357070c19a560a095dc713c458e80b108d04a03a315c5eca812f0487b9e29f93df088d208350d83c73ae,d 0xd150a95100302a659f8948c1b1f8486a76a48f53a383d17b7c97141258a07,d 0x2472b494211c108043a59378a70c0c1b080247f258645d976689eb22363a8e48bda47487238,d 0x3de0bf001418178f086c62f388862c1ea505204410a7c2180d91456b1000483e1f0f8640e9b62350245d2d1249838,d 0x100870a7eb5b88cdc2a51055c989fa960020d26fa8cc1c0628860190c2bc96a3140108ea90fc14105203a844c26188cc52120216544eb1b3f9f08d0e8ac5a990907408908e1b05e791a8142597b8304d0f9018482e8c00338102f14815321208b901a153f8b42e1b04061aa1d778805e1111db88abf11834ec3b1d834f028138308e030f090f1b68386c41d92f8535bab,d 0x10096c0ff1001c538421026c2673d9a0004064911052190c8640c351d16066613904a4004413611613a88c113295805068bf0cafc324a9eb24297806173905c1f87486611006020e308c3414044d9a47e1725cf9e21d64068c60b090b43c1130c50be130e940061861076309606c3a682f688ac39144381d0891,d 0x42c341f8b148257318c86131eaa4423e5488416210ce69ae063806d12f02d8186007008c6e80f930ce0ec6291e4140c1b2e44a18b11c850e43209407f0490019a131a09d6838,d 0x804f0b2082b02e65008884426dba7c600d288cdb02e08060403804338ac0e7f2ebc8709002a822a4381cf81f1d080241a86824442821801046e2c078f24d17d6a5a6c092bc0c023f8881418169c0525c12824304a03b940433770742011258ec0e50728701a158c05418472085030662b074fdbbc69ac0c3fa4960f218124302d8d198b04600b767c60185d8a74e425792c3e190f84cb85228e64840e2b8bc300b038d42c7f12848f5651619c8fdb073583a620e8f71eb506151b60d8d088243376b74783abe0a542342800ea22f478bc781b045f4443b3f91eb0330d09d1c593886c48111a01c841364a90453f1c498751b3086d9cbf00b1c0a172ba74002f37320a414d54b1f552008f40ac2d2994d2290da3d1ef008a7c708f0014945120c32c742c61cb0212c2e0609413df9e6fe141f078b2950f9500608,d 0x60a0b53a24103c802842616648a0ac5208a8d6a2f0c05be21b09834003a178c444161293dfeb21a05c10183a02c42e4008440882350b1f82b0c23d7e6c659e44c893624c3810bb871402c1eb7478551186c3085148b4008216c602c4a25035acc96104e301c099b3f85f0e0b41618135a05051a1044a80e208543468141544a6c298705a183584c565f6d9a72a143787b08830b0114441720a6e2c63f0443c31038813ebe488f9fe33bb4380ed30c2a8cc226d850447f14240581b4a8805e336431c0a0a29e984c3c50dd09612129e03658228296e902caa442c34b029b85802dba19424da64240e3c07c4abbfb01af5262a8f4ca5f57c102a3609820a066098c9da1625805ac134e060385019108411c20f64d2a1050c963190e23a02eccca68ce1f7e2a4ca220c0bcbe180b2c0a21cbe9846b9a149daca180d8c4301b7677024141f19986080e0f4b81a4584ea251995f00214210b45811093e4960a28134202164835d80d5103075313fafc8765092c83695009f07d003fdb9e82903081e6171d862d87e098503a3efa1bc566f9a87e0a0b158c03e140c0709404410d0361a0f858fe1f7e01a7c31030285e670fbf036082301526050d8883e65054d0ce3c1185cc29c3190c366ba4b44561d168b0222b5d865742352028624b34abc24410e15818a21f8d836131284c7874038b42e2f268cc3d1c0f075263b2291c525f1c1c4841a0895d205c0c9e8e81d3117c3562198ec24721995838354a78c6813511bc22610c848f4d60c1081b0e845763cbe12ce40608,d 0x5023f38a140c20d887c1a4b038683a2c091cdc611548284a320e8b414502407746b2097fbd6f00a9b85486fac2570984908122a96886cb7100401c282983840f064158f45c06309200cd53f9100c486098864b004d2ce21387aab90206e22c2c228c9e01ccb198a1260a4506d6c101d05dbfae,d 0xa060d23280712577161d06c3034884222d02d383261788c0530a5000434a109038960a3507c362d270285b591c1c4386fad46db81a4381876620e8f5812f2d12498a8,d 0x140a15268f06961a4130f086fb07208c884510009446c24d164f4dc05ef0115b0f9f326c470b851c015b390aa20000683f580ca9c361d12860a2006902084250991cad5d038bc0cb5373946a7503850c9194e020f576250a1063b36000f5a21d83b2c1e1d81cc6268e874bd47e71258a08,d 0x44f7a0aadac98b090a80228102e46414729b4541f091b868200734da81d0a989221b268705401393f422623819810ce116aac006bff9d68e8,d 0x80c341a1a0fce71a060ccd2a9583ae2c191f1787a900a7db158402b98780d53a30448766829c8ed13120a62e4d0cee2129adc456911649ab0684903066040cb203845601d8904de787132dd0fb1cdc0e3507d380e3c029764ea8a2ca7f557851120d39045f41c256d04aace9970b033b5a2000890621d0e062915058022e0f838103a0488275050c552278c83969ab,d 0x109229260a588c06adc05b95dd173701c9c0a0898ac2e42adbc36e53a88a069e188e40608,d 0xbdc2fd8255e884bb9f06d1e1d8f96026f67e0d4ca050db6408b305a7522191a078362d800e82e221a1600e1c13e34e3f80ca5c50408e8c00e37229500608,d 0x21311028d612199552c3c7c8503ef714044500e380046a50120443c3b2e1042a0e195b86a0d224a802351a84451371ea0e9611098f40a14669cc2424118ec3a1382253ca8f29838c6430302a8af71da5474151f8f85211150e81c4b39850444a33f98445c02167b61d0d8bc580d2b8644ee1558044c430d9383c071f0185e2932a01260a0a82592080830408b53807090410c2242428250284e720f2f41c0904874f81b0409439520a1fc241e2e068942f608ea7238,d 0x62a589a87bf1a2228816e2537c4c242428070b00109b34261e0696c0211040a2f4f61638c2c59f484a1448268a4762f35b00360c019e4000d2b85c484a250501c4f0689dc2e12998440be27f7030772d1258a07,d 0x1038503f4a143604418059c8b70519216f44309815f804239502e0e3315b4a86694342623010e82c1d5086039e31aca84cb2101b854813330db81a33944e6020202406237b2983ef31e069c009705ec261dc01142a654682826120fd328c3237f2dea14390783211309c0365f140f829cd5788106172c518c60431075e5e60c008321216d6c5ac1048c95c063798ccc123f894ed3603a841a32294c1a6ebc30c4ce1f0d9469e2029a38222ba7028dc18061cecc58039640e1c6d02612ce0507cc60b038d6d607330c2b014e682138150d860306a486c884585d02c3018071bc0e148837990303f958361dc003074114b1144c322282e8c2f0461c95692a8fce2d906949266834c2048062424040750a0a9740b3a81c6a72390a028648787eca41068306c890e07047ae1a88015dd069c00c350374494040b0a21c6c1ec153e1c8006c201418af090361105eec91,d 0x80c54061d8110e170e8b2f3180616455991899c3c81380e8371fdc07d84281410ca43c6686c30f02b1bc3bcc2abb84617098d83a93658347e184ca32be1430864fe661108154dd3c830b21f045bac41213bc9a4053a028641b09848ca1422b583adb0cb4c641d944a58e14c48006414208c064890828c2779130b23e117f804245c0a095236b19b604b327804c28552209b902a208483e6f11b1c1c9a0e940f004b59884a4a038a0341e500655243f53e9b8150d304090b10d2c423b69834ec1a0f9e6e73006a41dc3fdc09dc2170b9d0687c839e4262701ab40e13028fc57bd07230bc123c86c1881178190a0b4023c26220308000162582bc1056186c84bb5d1d0c2a20e068247f0508cbc383d048821d12504381029098c6333d830b22a19851d40d1207887654807c281f3089673ae,d 0x43e3244838e214240cc5630114fe1e6e03838860745889fc250c267900d0793972143f86cfc6f0f804a09c1a840463508044883d009d850205a948143f0b04828d60a9a86c0009a244608081c2041224120909a41de0700a0f830b3fd1684890ca139044e3f1884c1a781f4b644ee10080b1c40a9e42c2b18358a031250345e339f8e354c731b1de4061fa526682158a0462205045ae0665a24011fb394c201805804e4fd1c16d0c6e0424c0b9f08c40afd11e8841667510a01a42181fd2d37ac4203276636e06811aa0adee11390fc68651b23858205f138155d828a01a6a3109091ed05ab45cc8180d0ec30090841621111b0205537884446c1ecea399c1504cca5509abd8c3f3c82a2e2f1b050fe1b0e9a8701b4adf4c217019083ed82e1344e11311e04a8a9d94d1a0768aa42341981c4701b2504c4c5616fec4c0f2221f2a480d3299e26080959e1d130ec342c2b07132350d87e680d078901a64e985d001d73054b2084a83e302d4b4335a38,d 0x834192d588bc360200e605a04068c42066471a434b20597078cc7a960aa170bac42c31758d9aa41478c26e136316c3f51459f43cef7a3a5bfae,d 0x2654fa204a001186c3a1b0d81c8e360a7d030272086018681481f12122387fc2183ed75eca6198a5302e7384c8db20e038e2008e05c28221f1e008470f84c962a6307050dc058a46211068d4da13360c4dc950c43de72a0c1180eaa7d0c46c28083b4089467a8d0a0b151e8401b284b8668037b4c263f02ddba204fe0a1e41b189e4381a3ca65a25b14a001c7a3a8286bf30e835cc3c0bbcc420b0e08e1e0e379fc361842ed8327a12a6ce4126e8f182681e81ccc7a1a8a83053098cd0e1d970a08067e63a5bee8,d 0x48e9f0e8e8221c4506118380a0a9f2232b92cb80423884766ec30c4ca1869874b21b5d3ba2ee1473238e2b288a032210c0302a65038b050127f9280a9d0907884200a849421f030c45e640c8636a1e2108000db3f9d0306f339ac3eb055165721d09b3938e47e871743ff701dcca0088e88a5c54b04b207a0a4cc23506a8876f310109b618178709a1c06854b20700a5858037fb8c221a13a387e1a640219c75e71249838]
def sixHolesCells := sixHoles0 ++ sixHoles1
theorem finish (o : verify .ordinary ordinaryRows ordinaryCells = true)
    (s : verify .sixHoles sixHoleRows sixHolesCells = true) : RowsClosed :=
  assemble (rows _ _ _ o) (rows _ _ _ s)
end WitegNumericInstructions
end

section
namespace WitegRejectedCover
open WitegForest
theorem registered_premise_of_rows (closed : RowsClosed) :
    ∀ w : ℕ, 2626 ≤ w → w ≤ 24989 → w.Prime → w % 4 = 1 →
      WitegMaskTables.kept w = false →
      ∃ e : ℕ, e ≤ 53 ∧
        ((searchMode w e .ordinary).unresolved = 0 ∨
         (searchMode w e .sixHoles).unresolved = 0) := by
  intro w lo _hi _prime residue rejected
  exact of_rows closed lo residue rejected
end WitegRejectedCover
end

section
namespace OrdinaryProduct
open Finset
def known : Finset ℕ := {3, 5, 7, 19, 31, 223, 607}
def spent : ℕ := 3*5*7*19
def labels : ℕ := 31*223*607
private theorem known_values : (∏ p ∈ known, (p + 1)) = 2^23 * spent ∧
    (∏ p ∈ known, p) = spent * labels := by decide +kernel
noncomputable def removePrime (p : ℕ) : ℕ →* ℕ where
  toFun n := ordCompl[p] n
  map_one' := by simp
  map_mul' a b := Nat.ordCompl_mul a b p
noncomputable def strip (w z : ℕ) : ℕ →* ℕ :=
  (removePrime z).comp ((removePrime w).comp (removePrime 2))
private theorem remove_other {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : q ≠ p) :
    removePrime p q = q := by
  apply (Nat.ordCompl_eq_self_iff_zero_or_not_dvd q hp).mpr
  exact Or.inr (fun h => hne ((Nat.prime_dvd_prime_iff_eq hp hq).mp h).symm)
private theorem remove_self {p : ℕ} (hp : p.Prime) : removePrime p p = 1 := by
  change ordCompl[p] p = 1
  simpa using (Nat.ordCompl_self_pow (k := 1) hp)
theorem conditions {w z : ℕ} (hw : w.Prime) (hz : z.Prime) (hw2 : w ≠ 2)
    (hz2 : z ≠ 2) (hzw : z ≠ w) :
    strip w z 2 = 1 ∧ strip w z w = 1 ∧ strip w z z = 1 ∧
    ∀ p, p.Prime → p ≠ 2 → p ≠ w → p ≠ z → strip w z p = p := by
  simp only [strip, MonoidHom.comp_apply]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [remove_self Nat.prime_two, map_one, map_one]
  · rw [remove_other Nat.prime_two hw hw2, remove_self hw, map_one]
  · rw [remove_other Nat.prime_two hz hz2, remove_other hw hz hzw, remove_self hz]
  · intro p hp hp2 hpw hpz
    rw [remove_other Nat.prime_two hp hp2, remove_other hw hp hpw, remove_other hz hp hpz]
theorem initial {P N : Finset ℕ} {e : ℕ → ℕ} {w z A a : ℕ}
    (hw : w.Prime) (hz : z.Prime) (hw2 : w ≠ 2) (hz2 : z ≠ 2) (hzw : z ≠ w)
    (ordinary : ∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ p ≠ w ∧ p ≠ z)
    (repeated : ∀ p ∈ N, p = w ∨ p = z) (included : known ⊆ P)
    (balance : A * (∏ p ∈ P, (p+1)) = 2^a * (∏ p ∈ N, p^(e p)) * (∏ p ∈ P, p)) :
    (∏ p ∈ P \ known, strip w z (p+1)) ∣ labels * (∏ p ∈ P \ known, p) := by
  let f := strip w z
  obtain ⟨two, first, second, other⟩ := conditions hw hz hw2 hz2 hzw
  have fix (p : ℕ) (hp : p ∈ P) : f p = p := by
    obtain ⟨pr, n2, nw, nz⟩ := ordinary p hp
    exact other p pr n2 nw nz
  have cleanSpent : f spent = spent := by
    have h3 := fix 3 (included (by decide)); have h5 := fix 5 (included (by decide))
    have h7 := fix 7 (included (by decide)); have h19 := fix 19 (included (by decide))
    simp only [spent, map_mul, h3, h5, h7, h19]
  have killed : (∏ p ∈ N, f (p ^ e p)) = 1 := by
    apply Finset.prod_eq_one
    intro p hp
    rcases repeated p hp with h | h
    · rw [h, map_pow, show f w = 1 from first, one_pow]
    · rw [h, map_pow, show f z = 1 from second, one_pow]
  have killed_powers : (∏ p ∈ N, (f p) ^ e p) = 1 := by
    simpa only [map_pow] using killed
  have fixed_prod : (∏ p ∈ P, f p) = ∏ p ∈ P, p := Finset.prod_congr rfl fix
  have all : (∏ p ∈ P, (p+1)) ∣ 2^a * (∏ p ∈ N, p^e p) * (∏ p ∈ P, p) := by
    rw [← balance]
    exact dvd_mul_left _ _
  obtain ⟨q, hq⟩ := all
  have mapped := congrArg f hq
  simp only [map_mul, map_pow, map_prod, show f 2 = 1 from two, one_pow,
    one_mul, killed_powers, fixed_prod] at mapped
  have splitId := Finset.prod_sdiff included (f := fun p : ℕ => p)
  have re : (∏ p ∈ known, f (p+1)) = spent := by
    rw [← map_prod, known_values.1, map_mul, map_pow, show f 2 = 1 from two, one_pow, one_mul, cleanSpent]
  have mappedSplit := Finset.prod_sdiff included (f := fun p : ℕ => f (p+1))
  rw [← splitId, known_values.2, ← mappedSplit, re] at mapped
  refine ⟨f q, ?_⟩
  apply Nat.eq_of_mul_eq_mul_left (show 0 < spent by decide)
  calc
    spent * (labels * (∏ p ∈ P \ known,p)) = (∏ p ∈ P \ known,p) * (spent * labels) := by ac_rfl
    _ = ((∏ p ∈ P \ known, f (p+1)) * spent) * f q := mapped
    _ = spent * ((∏ p ∈ P \ known, f (p+1)) * f q) := by ac_rfl
end OrdinaryProduct
end

section
namespace OrdinaryProduct
open Finset
theorem from_registered {n w z : ℕ} (unit : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ q, q.Prime ∧ q ≠ 2 ∧ q^2 ∣ n ↔ q=w ∨ q=z)
    (wlo : 2100 ≤ w) (whi : w ≤ 24989) (zlo : 54525953 ≤ z)
    (forced : ∀ q ∈ ([3,5,7,19,31,223,607] : List ℕ), q ∣ n)
    (v : 128 ≤ padicValNat 2 n) :
    let P := (n.primeFactors.erase 2).filter (fun p => p ∉ ({z,w} : Finset ℕ))
    (∏ p ∈ P \ known, strip w z (p+1)) ∣ labels * (∏ p ∈ P \ known, p) := by
  let K : Finset ℕ := {z,w}
  let P := (n.primeFactors.erase 2).filter (fun p => p ∉ K)
  let N := (n.primeFactors.erase 2).filter (fun p => p ∈ K)
  have hS (q : ℕ) : q ∈ K ↔ q.Prime ∧ q ≠ 2 ∧ q^2 ∣ n := by
    simpa [K,or_comm] using (rep q).symm
  obtain ⟨hw,hw2,_⟩ := (rep w).mpr (Or.inl rfl)
  obtain ⟨hz,hz2,_⟩ := (rep z).mpr (Or.inr rfl)
  have simple (p : ℕ) (mp : p ∈ n.primeFactors) (n2 : p ≠ 2) (nk : p ∉ K) :
      n.factorization p = 1 := by
    have out : p ≠ z ∧ p ≠ w := by simpa [K] using nk
    exact OMA.Erdos1052HighSupplier.simple_of_not_kernel unit hS (Nat.prime_of_mem_primeFactors mp)
      n2 (Nat.dvd_of_mem_primeFactors mp) out.1 out.2
  have eqn := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.kernel_balance unit
    (dvd_of_one_le_padicValNat (by omega : 1 ≤ padicValNat 2 n)) simple
  have ordinary (p : ℕ) (hp : p ∈ P) : p.Prime ∧ p ≠ 2 ∧ p ≠ w ∧ p ≠ z := by
    obtain ⟨hp',out⟩ := Finset.mem_filter.mp hp
    have ne : p ≠ z ∧ p ≠ w := by simpa [K] using out
    exact ⟨Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp'), Finset.ne_of_mem_erase hp', ne.2, ne.1⟩
  have members (p : ℕ) (hp : p ∈ N) : p = w ∨ p = z := by
    simpa [K,or_comm] using (Finset.mem_filter.mp hp).2
  have incl : known ⊆ P := by
    intro p hp
    have vals : p=3 ∨ p=5 ∨ p=7 ∨ p=19 ∨ p=31 ∨ p=223 ∨ p=607 := by simpa [known] using hp
    have small : p ≤ 607 := by omega
    have nottwo : p ≠ 2 := by omega
    have isprime : p.Prime := by
      rcases vals with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num1
    have hdvd := forced p (by simpa using vals)
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_erase.mpr ⟨nottwo,Nat.mem_primeFactors.mpr ⟨isprime,hdvd,unit.2.ne'⟩⟩,
      by simp [K]; omega⟩
  exact initial (e := n.factorization) hw hz hw2 hz2 (by omega) ordinary members incl eqn
end OrdinaryProduct
end

section
namespace WitegTerminalCoverage
abbrev Exponents := ℕ × ℕ × ℕ
def value (w z : ℕ) (x : Exponents) : ℕ := 2^x.1 * w^x.2.1 * z^x.2.2
def terminal (w z p : ℕ) : Prop := (p+1).primeFactors ⊆ {2,w,z}
def omitted (K I : ℕ) (x : Exponents) : Prop :=
  0 < x.2.2 ∨ (x.2.2 = 0 ∧ I < x.2.1) ∨
    (x.2.2 = 0 ∧ x.2.1 ≤ I ∧ K < x.1)
end WitegTerminalCoverage
end

section
namespace WitegStripSupport
noncomputable abbrev residual (w z n : ℕ) := ordCompl[z] (ordCompl[w] (ordCompl[2] n))
private theorem outside_dvd {q n w z : ℕ} (prime : q.Prime) (hw : w.Prime) (hz : z.Prime)
    (q2 : q ≠ 2) (qw : q ≠ w) (qz : q ≠ z) (dv : q ∣ n) :
    q ∣ residual w z n := by
  have avoids {r : ℕ} (pr : r.Prime) (ne : q ≠ r) : ¬r ∣ q :=
    fun h => ne ((Nat.prime_dvd_prime_iff_eq pr prime).mp h).symm
  exact Nat.dvd_ordCompl_of_dvd_not_dvd
    (Nat.dvd_ordCompl_of_dvd_not_dvd (Nat.dvd_ordCompl_of_dvd_not_dvd dv
      (avoids Nat.prime_two q2)) (avoids hw qw)) (avoids hz qz)
theorem residual_one_iff {n w z : ℕ} (hn : n ≠ 0) (hw : w.Prime) (hz : z.Prime) :
    residual w z n = 1 ↔ n.primeFactors ⊆ ({2,w,z} : Finset ℕ) := by
  let a := ordCompl[2] n
  let b := ordCompl[w] a
  have ha : a ≠ 0 := (Nat.ordCompl_pos 2 hn).ne'
  have hb : b ≠ 0 := (Nat.ordCompl_pos w ha).ne'
  have intoB : residual w z n ∣ b := Nat.ordCompl_dvd b z
  have intoA : b ∣ a := Nat.ordCompl_dvd a w
  have intoN : a ∣ n := Nat.ordCompl_dvd n 2
  constructor
  · intro one q hq
    by_contra h
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at h
    have div := outside_dvd (Nat.prime_of_mem_primeFactors hq) hw hz h.1 h.2.1 h.2.2
      (Nat.dvd_of_mem_primeFactors hq)
    rw [one] at div
    exact (Nat.prime_of_mem_primeFactors hq).ne_one (Nat.eq_one_of_dvd_one div)
  · intro supported
    by_contra notOne
    let q := (residual w z n).minFac
    have prime : q.Prime := Nat.minFac_prime notOne
    have dq : q ∣ residual w z n := Nat.minFac_dvd _
    have cb := dvd_trans dq intoB
    have ca := dvd_trans cb intoA
    have member := supported (Nat.mem_primeFactors.mpr ⟨prime, dvd_trans ca intoN, hn⟩)
    simp only [Finset.mem_insert,Finset.mem_singleton] at member
    rcases member with eq | eq | eq
    · exact Nat.not_dvd_ordCompl Nat.prime_two hn ((congrArg (fun t => t ∣ a) eq).mp ca)
    · exact Nat.not_dvd_ordCompl hw ha ((congrArg (fun t => t ∣ b) eq).mp cb)
    · exact Nat.not_dvd_ordCompl hz hb ((congrArg (fun t => t ∣ residual w z n) eq).mp dq)
theorem split_successor {p w z : ℕ} (hw2 : w ≠ 2) (hz2 : z ≠ 2) (hzw : z ≠ w)
    (evenSucc : 2 ∣ p+1) :
    let n := p+1
    let k := n.factorization 2
    let i := n.factorization w
    let j := n.factorization z
    0 < k ∧ (w^i * (z^j * residual w z n)) % 2 = 1 ∧
      n = 2^k * (w^i * (z^j * residual w z n)) := by
  dsimp only
  let n := p+1
  let a := ordCompl[2] n
  let b := ordCompl[w] a
  have hn : n ≠ 0 := Nat.succ_ne_zero p
  have f2 : n = 2^n.factorization 2 * a := (Nat.ordProj_mul_ordCompl_eq_self n 2).symm
  have fw : a = w^n.factorization w * b := by
    have e := (Nat.ordProj_mul_ordCompl_eq_self a w).symm
    have same : a.factorization w = n.factorization w := by
      change (ordCompl[2] n).factorization w = _
      rw [Nat.factorization_ordCompl, Finsupp.erase_ne hw2]
    exact e.trans (congrArg (fun t => w^t * b) same)
  have fz : b = z^n.factorization z * residual w z n := by
    have e := (Nat.ordProj_mul_ordCompl_eq_self b z).symm
    have same : b.factorization z = n.factorization z := by
      change (ordCompl[w] (ordCompl[2] n)).factorization z = _
      rw [Nat.factorization_ordCompl,Finsupp.erase_ne hzw,Nat.factorization_ordCompl,Finsupp.erase_ne hz2]
    exact e.trans (congrArg (fun t => z^t * residual w z n) same)
  have tail := fw.trans (congrArg (fun t => w^n.factorization w * t) fz)
  have odd : a % 2 = 1 := by
    have h : a % 2 ≠ 0 := fun zero => (Nat.not_dvd_ordCompl Nat.prime_two hn) (Nat.dvd_of_mod_eq_zero zero)
    omega
  exact ⟨Nat.prime_two.factorization_pos_of_dvd hn evenSucc, (congrArg (· % 2) tail).symm.trans odd,
    f2.trans (congrArg (fun t => 2^n.factorization 2 * t) tail)⟩
end WitegStripSupport
end

section
namespace WitegOrdinaryCapacity
open WitegRefinedPrices WitegTagCancellation WitegSixSlabFloor
open scoped Classical
end WitegOrdinaryCapacity
end

section
namespace WitegDonorFilter
private theorem reduced_square_mul (x b m : Nat) :
    ((x % m)^2 * b) % m = (x^2 * b) % m := by
  calc
    _ = (((x % m)^2) % m * (b % m)) % m := Nat.mul_mod _ _ _
    _ = ((x^2 % m) * (b % m)) % m := by rw [← Nat.pow_mod x 2 m]
    _ = _ := (Nat.mul_mod _ _ _).symm
theorem powStep_spec (fuel a m e : Nat) (enough : e < 2^fuel) :
    powStep a m fuel e = a^e % m := by
  induction fuel generalizing e with
  | zero =>
    have ez : e = 0 := by simpa using enough
    simp [ez, powStep]
  | succ fuel ih =>
    have half : e/2 < 2^fuel := (Nat.div_lt_iff_lt_mul (by decide)).2 (by simpa [Nat.pow_succ] using enough)
    have decomp : (a^(e/2))^2 * a^(e%2) = a^e := by
      rw [← Nat.pow_mul, ← Nat.pow_add]
      congr 1
      omega
    rw [powStep, ih _ half, reduced_square_mul, decomp]
theorem powMod_spec (a e m : Nat) : powMod a e m = a^e % m := by
  apply powStep_spec
  by_cases h : e = 0
  · simp [h]
  · exact (Nat.log2_lt h).mp (Nat.lt_succ_self _)
theorem permitted_of_tests {w p : Nat} (large : 2100 ≤ p) (ne : p ≠ w)
    (saturated : ∀ q ∈ [3,5,7,19], ¬q ∣ p+1)
    (fermat : ∀ a ∈ [2,3,5,7,11], a^(p-1) % p = 1) :
    permitted w p = true := by
  simp only [permitted, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, bne_iff_ne, beq_iff_eq]
  refine ⟨⟨⟨large,ne⟩,?_⟩,?_⟩
  · intro q hq hzero
    exact saturated q hq (Nat.dvd_of_mod_eq_zero hzero)
  · intro a ha
    rw [powMod_spec,fermat a ha]
theorem large_z_donor {p z : Nat} (hp : 3 < p) (hz : z % 3 = 2)
    (prime : ∀ d, d ∣ p → d=1 ∨ d=p) (supplies : 2*z ∣ p+1) :
    4*z ≤ p+1 := by
  obtain ⟨m, hm⟩ := supplies
  have hne : m ≠ 1 := by
    intro one
    rw [one, Nat.mul_one] at hm
    have hdiv : 3 ∣ p := Nat.dvd_of_mod_eq_zero (by omega)
    obtain h | h := prime 3 hdiv <;> omega
  have mpos : m ≠ 0 := by intro zero; simp [zero] at hm
  have lower := Nat.mul_le_mul_left (2*z) (show 2 ≤ m by omega)
  calc
    4*z = 2*z*2 := by omega
    _ ≤ 2*z*m := lower
    _ = p+1 := hm.symm
end WitegDonorFilter
end

section
namespace WitegPrimeFilter
theorem permitted_prime {w p : ℕ} (hp : p.Prime) (large : 2100 ≤ p) (ne : p ≠ w)
    (saturated : ∀ q ∈ [3,5,7,19], ¬q ∣ p+1) :
    WitegDonorFilter.permitted w p = true := by
  apply WitegDonorFilter.permitted_of_tests large ne saturated
  intro a ha
  have bounds : a ≠ 0 ∧ a ≤ 11 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    omega
  have cop := (Nat.coprime_of_lt_prime bounds.1 (by omega : a < p) hp).symm
  have h := Nat.ModEq.pow_card_sub_one_eq_one hp cop
  change a^(p-1) % p = 1 % p at h
  simpa only [Nat.mod_eq_of_lt (by omega : 1 < p)] using h
end WitegPrimeFilter
end

section
namespace WitegSaturatedLedger
private theorem small_coprime_product {r L : Nat} {resources : List Nat}
    (pos : 0 < r) (small : r < L) (large : ∀ q ∈ resources, L ≤ q)
    (prime : ∀ q ∈ resources, ∀ d, d ∣ q → d = 1 ∨ d = q) :
    Nat.Coprime r resources.prod := by
  have h := WitegFiniteAbundance.costs_coprime_vertices (costs := [r])
    (L := L) (vertices := resources) (by simpa using And.intro pos small) large prime
  simpa using h
private theorem mem_dvd_prod {xs : List Nat} {d : Nat} (hd : d ∈ xs) : d ∣ xs.prod := by
  induction xs with
  | nil => simp at hd
  | cons x xs ih =>
    rcases List.mem_cons.mp hd with e | hx
    · subst x
      exact Nat.dvd_mul_right _ _
    · exact Nat.dvd_trans (ih hx) (Nat.dvd_mul_left _ _)
theorem no_small_divisor {w z r : Nat} {tags pending : List Nat} {d : Nat → Nat}
    (rlo : 1 < r) (rhi : r < 31) (odd : Nat.Coprime r 2)
    (bases : ∀ q ∈ [w,z], 31 ≤ q)
    (basePrime : ∀ q ∈ [w,z], ∀ a, a ∣ q → a = 1 ∨ a = q)
    (large : ∀ q ∈ tags ++ pending, 31 ≤ q)
    (prime : ∀ q ∈ tags ++ pending, ∀ a, a ∣ q → a = 1 ∨ a = q)
    (ledger : (pending.map d).prod ∣ tags.prod * pending.prod)
    {p k i j : Nat} (hp : p ∈ pending)
    (form : p+1 = (2^k * w^i * z^j) * d p) : ¬r ∣ p+1 := by
  have oneBase (q : Nat) (hq : q ∈ [w,z]) : Nat.Coprime r q := by
    have hc := small_coprime_product (resources := [q]) (L := 31)
      (show 0 < r by omega) rhi (by simpa using bases q hq) (by simpa using basePrime q hq)
    simpa using hc
  have cof : Nat.Coprime r (2^k * w^i * z^j) :=
    ((odd.pow_right k).mul_right ((oneBase w (by simp)).pow_right i)).mul_right
      ((oneBase z (by simp)).pow_right j)
  have resource := small_coprime_product (show 0 < r by omega) rhi large prime
  rw [List.prod_append] at resource
  intro divides
  rw [form] at divides
  have cost := cof.dvd_of_dvd_mul_left divides
  have used := mem_dvd_prod (List.mem_map.mpr ⟨p, hp, rfl⟩ : d p ∈ pending.map d)
  have paid := Nat.dvd_trans (Nat.dvd_trans cost used) ledger
  have one := Nat.dvd_gcd (Nat.dvd_refl r) paid
  rw [show Nat.gcd r (tags.prod * pending.prod) = 1 from resource] at one
  have := Nat.eq_one_of_dvd_one one
  omega
end WitegSaturatedLedger
end

section
namespace WitegRegisteredStart
open Finset
def tags : List ℕ := [31,223,607]
noncomputable def remaining (n w z : ℕ) : Finset ℕ :=
  (n.primeFactors.erase 2).filter (fun p => p ∉ ({z,w} : Finset ℕ)) \ OrdinaryProduct.known
noncomputable def pending (n w z : ℕ) : List ℕ := (remaining n w z).sort
private theorem tag_facts {q : ℕ} (h : q ∈ tags) : q.Prime ∧ 31 ≤ q ∧ q ≤ 607 := by
  simp only [tags,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl <;> exact ⟨by norm_num1, by decide, by decide⟩
private theorem sorted_product (S : Finset ℕ) (f : ℕ → ℕ) :
    (S.sort.map f).prod = ∏ p ∈ S, f p := by
  simpa only [Finset.sort_toFinset] using (List.prod_toFinset f (S.sort_nodup (· ≤ ·))).symm
theorem initial_state {n w z : ℕ} (unit : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ q, q.Prime ∧ q ≠ 2 ∧ q^2 ∣ n ↔ q=w ∨ q=z)
    (wlo : 2100 ≤ w) (whi : w ≤ 24989) (zlo : 54525953 ≤ z)
    (forced : ∀ q ∈ ([3,5,7,19,31,223,607] : List ℕ), q ∣ n)
    (small : ∀ q, q.Prime → q ∣ n → q < 2100 →
      q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 ∨ q=223 ∨ q=607)
    (binary : 128 ≤ padicValNat 2 n) :
    let Q := pending n w z
    Q.SortedLT ∧ (tags ++ Q).Nodup ∧
    (∀ q ∈ tags ++ Q, q.Prime ∧ 31 ≤ q) ∧
    (Q.map (fun p => OrdinaryProduct.strip w z (p+1))).prod ∣ tags.prod * Q.prod ∧
    ∀ p ∈ Q, 2100 ≤ p ∧ 2 ∣ p+1 ∧ p ≠ w ∧ p ≠ z ∧
      WitegDonorFilter.permitted w p = true := by
  let Q := pending n w z
  let d (p : ℕ) := OrdinaryProduct.strip w z (p+1)
  obtain ⟨hw,hw2,_⟩ := (rep w).mpr (Or.inl rfl)
  obtain ⟨hz,hz2,_⟩ := (rep z).mpr (Or.inr rfl)
  have hzw : z ≠ w := by omega
  have actual {p : ℕ} (hp : p ∈ Q) : p.Prime ∧ 2100 ≤ p ∧ p ≠ w ∧ p ≠ z ∧ 2 ∣ p+1 := by
    have mem : p ∈ remaining n w z := (Finset.mem_sort (· ≤ ·)).mp hp
    obtain ⟨inside, fresh⟩ := Finset.mem_sdiff.mp mem
    obtain ⟨erased,other⟩ := Finset.mem_filter.mp inside
    have member := Finset.mem_of_mem_erase erased
    have prime := Nat.prime_of_mem_primeFactors member
    have ne2 := Finset.ne_of_mem_erase erased
    have excluded : p ≠ z ∧ p ≠ w := by simpa only [Finset.mem_insert,Finset.mem_singleton,not_or] using other
    have lower : 2100 ≤ p := by
      by_contra h
      obtain is2 | hsmall := small p prime (Nat.dvd_of_mem_primeFactors member) (by omega)
      · exact ne2 is2
      · exact fresh (by simpa only [OrdinaryProduct.known,Finset.mem_insert,Finset.mem_singleton] using hsmall)
    obtain ⟨b,odd⟩ := prime.odd_of_ne_two ne2
    exact ⟨prime,lower,excluded.2,excluded.1,⟨b+1, by omega⟩⟩
  have pool (p : ℕ) (hp : p ∈ tags ++ Q) : p.Prime ∧ 31 ≤ p := by
    rcases List.mem_append.mp hp with ht|hq
    · exact ⟨(tag_facts ht).1,(tag_facts ht).2.1⟩
    · exact ⟨(actual hq).1, (by decide : 31 ≤ 2100).trans (actual hq).2.1⟩
  have distinct : (tags ++ Q).Nodup := by
    refine List.nodup_append.mpr ⟨by decide, (remaining n w z).sort_nodup (· ≤ ·), ?_⟩
    intro p hp q hq
    have := (tag_facts hp).2.2
    have := (actual hq).2.1
    omega
  have ledger : (Q.map d).prod ∣ tags.prod * Q.prod := by
    have reg := OrdinaryProduct.from_registered unit rep wlo whi zlo forced binary
    have own : (Q.map d).prod = ∏ p ∈ remaining n w z, d p := sorted_product _ _
    have primes : Q.prod = ∏ p ∈ remaining n w z, p := by
      simpa only [Q,pending,List.map_id_fun,id_eq] using sorted_product (remaining n w z) id
    rw [own,primes]
    exact reg
  refine ⟨(remaining n w z).sortedLT_sort,distinct,pool,ledger,?_⟩
  intro p hp
  obtain ⟨hprime,lower,pw,pz,even⟩ := actual hp
  refine ⟨lower,even,pw,pz,WitegPrimeFilter.permitted_prime hprime lower pw ?_⟩
  intro r hr
  have rvals : r=3 ∨ r=5 ∨ r=7 ∨ r=19 := by simpa using hr
  have rb : 1 < r ∧ r < 31 ∧ Nat.Coprime r 2 := by
    rcases rvals with rfl|rfl|rfl|rfl <;> decide
  obtain ⟨_,_,form⟩ := WitegStripSupport.split_successor hw2 hz2 hzw even
  refine WitegSaturatedLedger.no_small_divisor rb.1 rb.2.1 rb.2.2
    (w := w) (z := z) (tags := tags) (pending := Q) (d := d)
    (k := (p+1).factorization 2) (i := (p+1).factorization w) (j := (p+1).factorization z)
    ?_ ?_ ?_ ?_ ledger hp ?_
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl|rfl <;> omega
  · intro q hq t
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl|rfl
    · exact (Nat.dvd_prime hw).mp
    · exact (Nat.dvd_prime hz).mp
  · exact fun q hq => (pool q hq).2
  · exact fun q hq t => (Nat.dvd_prime (pool q hq).1).mp
  · have hd : d p = WitegStripSupport.residual w z (p+1) := rfl
    rw [hd]
    simpa only [Nat.mul_assoc] using form
end WitegRegisteredStart
end

section
namespace WitegBalance
open WitegForest
abbrev forced : List Nat := [3,5,7,19,31,223,607]
theorem initial_of_unitary_kernel {pending : List Nat} {u v w : Nat}
    (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) (pos : ∀ p ∈ pending, 0 < p)
    (kernel : ((u+1)*(v+1)*(w+1)) * ((pending.map Nat.succ).prod*(forced.map Nat.succ).prod)
      = (2*(u*v*w))*(pending.prod*forced.prod)) :
    Balanced Fraction.one pending ((u+1)*(v+1)*(w+1)) (u*v*w) 4196191 4194304 := by
  apply initial (Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)) (Nat.succ_pos _))
    (Nat.mul_pos (Nat.mul_pos hu hv) hw) (by decide) pos
  let g := 2*3*5*7*19
  have up : (forced.map Nat.succ).prod = g*4194304 := by decide
  have down : 2*forced.prod = g*4196191 := by decide
  apply Nat.eq_of_mul_eq_mul_left (show 0 < g by decide)
  calc
    _ = ((u+1)*(v+1)*(w+1)) * ((pending.map Nat.succ).prod*(forced.map Nat.succ).prod) := by
      change g * ((pending.map Nat.succ).prod * ((u+1)*(v+1)*(w+1)) * 4194304) = _
      rw [up]; ac_rfl
    _ = (2*(u*v*w))*(pending.prod*forced.prod) := kernel
    _ = (u*v*w)*pending.prod*(2*forced.prod) := by ac_rfl
    _ = _ := by rw [down]; ac_rfl
end WitegBalance
end

section
namespace WitegRegisteredBalance
open Finset WitegBalance WitegForest
private theorem sorted_product (S : Finset ℕ) (f : ℕ → ℕ) :
    (S.sort.map f).prod = ∏ p ∈ S, f p := by
  simpa only [Finset.sort_toFinset] using (List.prod_toFinset f (S.sort_nodup (· ≤ ·))).symm
theorem from_registered {n w z : ℕ} (unit : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ q, q.Prime ∧ q ≠ 2 ∧ q^2 ∣ n ↔ q=w ∨ q=z)
    (wlo : 2100 ≤ w) (whi : w ≤ 24989) (zlo : 54525953 ≤ z)
    (forcedDiv : ∀ q ∈ ([3,5,7,19,31,223,607] : List ℕ), q ∣ n)
    (binary : 128 ≤ padicValNat 2 n) :
    let P := (n.primeFactors.erase 2).filter (fun p => p ∉ ({z,w} : Finset ℕ))
    let Q := (P \ OrdinaryProduct.known).sort
    let u := 2 ^ n.factorization 2
    let v := w ^ n.factorization w
    let t := z ^ n.factorization z
    Balanced Fraction.one Q ((u+1)*(v+1)*(t+1)) (u*v*t) 4196191 4194304 := by
  let K : Finset ℕ := {z,w}
  let P := (n.primeFactors.erase 2).filter (fun p => p ∉ K)
  let N := (n.primeFactors.erase 2).filter (fun p => p ∈ K)
  let Q := (P \ OrdinaryProduct.known).sort
  let u := 2 ^ n.factorization 2
  let v := w ^ n.factorization w
  let t := z ^ n.factorization z
  have hzw : z ≠ w := by omega
  have hS (q : ℕ) : q ∈ K ↔ q.Prime ∧ q ≠ 2 ∧ q^2 ∣ n := by
    simpa [K,or_comm] using (rep q).symm
  have simple (p : ℕ) (mem : p ∈ n.primeFactors) (ne2 : p ≠ 2) (out : p ∉ K) :
      n.factorization p = 1 := by
    have apart : p ≠ z ∧ p ≠ w := by simpa [K] using out
    exact OMA.Erdos1052HighSupplier.simple_of_not_kernel unit hS (Nat.prime_of_mem_primeFactors mem)
      ne2 (Nat.dvd_of_mem_primeFactors mem) apart.1 apart.2
  have same : N = K := by
    ext p
    constructor
    · exact fun hp => (Finset.mem_filter.mp hp).2
    · intro pk
      obtain ⟨prime,p2,square⟩ := (hS p).mp pk
      have dv : p ∣ n := dvd_trans (show p ∣ p^2 by rw [pow_two]; exact Nat.dvd_mul_right _ _) square
      exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr
        ⟨p2,Nat.mem_primeFactors.mpr ⟨prime,dv,unit.2.ne'⟩⟩,pk⟩
  have includes : OrdinaryProduct.known ⊆ P := by
    intro q hq
    have vals : q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 ∨ q=223 ∨ q=607 := by
      simpa [OrdinaryProduct.known] using hq
    have limit : q ≤ 607 := by omega
    have prime : q.Prime := by
      rcases vals with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num1
    have dvd := forcedDiv q (by simpa using vals)
    exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr
      ⟨by omega,Nat.mem_primeFactors.mpr ⟨prime,dvd,unit.2.ne'⟩⟩,by simp [K]; omega⟩
  have pos (q : ℕ) (hq : q ∈ Q) : 0 < q := by
    have before := (Finset.mem_sort (· ≤ ·)).mp hq
    have ordinary := (Finset.mem_sdiff.mp before).1
    exact (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp ordinary).1)).pos
  have np : (∏ p ∈ P, (p+1)) = (Q.map Nat.succ).prod*(forced.map Nat.succ).prod := by
    have first : (Q.map Nat.succ).prod = ∏ p ∈ P \ OrdinaryProduct.known, (p+1) := by
      simpa only [Nat.succ_eq_add_one] using
        sorted_product (P \ OrdinaryProduct.known) Nat.succ
    have second : (forced.map Nat.succ).prod = ∏ p ∈ OrdinaryProduct.known, (p+1) := by decide +kernel
    rw [first, second, Finset.prod_sdiff includes]
  have dp : (∏ p ∈ P, p) = Q.prod*forced.prod := by
    have first : Q.prod = ∏ p ∈ P \ OrdinaryProduct.known, p := by
      simpa only [List.map_id_fun,id_eq] using sorted_product (P \ OrdinaryProduct.known) id
    have second : forced.prod = ∏ p ∈ OrdinaryProduct.known, p := by decide +kernel
    rw [first, second, Finset.prod_sdiff includes]
  have nn : (∏ q ∈ N, (1+q^n.factorization q)) = (v+1)*(t+1) := by
    rw [same]
    simp [K,v,t,hzw,Nat.add_comm,Nat.mul_comm]
  have nd : (∏ q ∈ N, q^n.factorization q) = v*t := by
    rw [same]
    simp [K,v,t,hzw,Nat.mul_comm]
  have equation := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.kernel_balance unit
    (dvd_of_one_le_padicValNat (by omega : 1 ≤ padicValNat 2 n)) simple
  change (u+1)*(∏ q ∈ N,(1+q^n.factorization q))*(∏ p ∈ P,(p+1)) =
    2^(n.factorization 2+1)*(∏ q ∈ N,q^n.factorization q)*(∏ p ∈ P,p) at equation
  apply initial_of_unitary_kernel (pow_pos (by decide : 0 < (2 : ℕ)) _)
    (pow_pos (by omega : 0 < w) _) (pow_pos (by omega : 0 < z) _) pos
  simpa only [nn,nd,np,dp,Nat.pow_succ,u,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using equation
end WitegRegisteredBalance
end

section
namespace WitegChoiceCoverage
theorem select_sublist {α : Type} [DecidableEq α] {actual candidates : List α}
    (distinct : actual.Nodup) (covered : actual ⊆ candidates) :
    ∃ selected : List α, selected.Sublist candidates ∧ selected.Perm actual := by
  induction candidates generalizing actual with
  | nil =>
    cases actual with
    | nil => exact ⟨[], .slnil, .nil⟩
    | cons x xs => exact False.elim (List.not_mem_nil (covered (show x ∈ x :: xs by simp)))
  | cons x xs ih =>
    by_cases found : x ∈ actual
    · have rest : actual.erase x ⊆ xs := by
        intro y hy
        obtain ⟨hne, member⟩ := distinct.mem_erase_iff.mp hy
        exact (List.mem_cons.mp (covered member)).resolve_left hne
      obtain ⟨selected, sub, perm⟩ := ih (distinct.erase x) rest
      exact ⟨x :: selected, .cons_cons x sub, (perm.cons x).trans (List.perm_cons_erase found).symm⟩
    · have rest : actual ⊆ xs := by
        intro y hy
        exact (List.mem_cons.mp (covered hy)).resolve_left (fun h => found (h ▸ hy))
      obtain ⟨selected, sub, perm⟩ := ih distinct rest
      exact ⟨selected, .cons x sub, perm⟩
private theorem perm_prod {xs ys : List Nat} (p : xs.Perm ys) : xs.prod = ys.prod := by
  induction p with
  | nil => rfl
  | cons x _ ih => simp [ih]
  | swap x y xs => simp only [List.prod_cons]; ac_rfl
  | trans _ _ ih jh => exact ih.trans jh
theorem child_exists {pool L remainingCost : Nat} {candidates actual : List (Nat × Nat)}
    {later : List Nat} (distinct : actual.Nodup) (covered : actual ⊆ candidates)
    (small : ∀ d ∈ actual.map Prod.snd, 0 < d ∧ d < L)
    (large : ∀ q ∈ actual.map Prod.fst ++ later, L ≤ q)
    (prime : ∀ q ∈ actual.map Prod.fst ++ later, ∀ d, d ∣ q → d = 1 ∨ d = q)
    (ledger : (actual.map Prod.snd).prod * remainingCost ∣
      pool * ((actual.map Prod.fst).prod * later.prod)) :
    ∃ selected ∈ WitegFiniteAbundance.admissibleChoices pool candidates,
      selected.Perm actual ∧ remainingCost ∣
        ((pool / (selected.map Prod.snd).prod) * (selected.map Prod.fst).prod) * later.prod := by
  obtain ⟨selected, sub, perm⟩ := select_sublist distinct covered
  have sameCosts := perm.map Prod.snd
  have samePrimes := (perm.map Prod.fst).append_right later
  have choice := WitegFiniteAbundance.selection_preserves_ledger sub
    (fun d hd => small d (sameCosts.mem_iff.mp hd))
    (fun q hq => large q (samePrimes.mem_iff.mp hq))
    (fun q hq => prime q (samePrimes.mem_iff.mp hq))
    (by simpa only [perm_prod sameCosts, perm_prod (perm.map Prod.fst)] using ledger)
  exact ⟨selected, choice.1, perm, choice.2⟩
end WitegChoiceCoverage
end

section
namespace WitegChildState
abbrev kept (tags : List Nat) (chosen : List (Nat × Nat)) : Nat × List Nat :=
  WitegTagConsume.consume tags (tags.prod / (chosen.map Prod.snd).prod)
def nextTags (tags : List Nat) (chosen : List (Nat × Nat)) : List Nat :=
  (chosen.map Prod.fst ++ (kept tags chosen).2).mergeSort
private theorem prod_perm {xs ys : List Nat} (p : xs.Perm ys) : xs.prod = ys.prod := by
  induction p with
  | nil => rfl
  | cons x _ ih => simp [ih]
  | swap x y xs => simp only [List.prod_cons]; ac_rfl
  | trans _ _ ih jh => exact ih.trans jh
theorem represents_slab {tags later : List Nat} {actual candidates : List (Nat × Nat)}
    {L remaining : Nat}
    (tagpos : ∀ q ∈ tags, 0 < q)
    (tagprime : ∀ q ∈ tags, ∀ d, d ∣ q → d=1 ∨ d=q)
    (distinct : actual.Nodup) (covered : actual ⊆ candidates)
    (small : ∀ d ∈ actual.map Prod.snd, 0 < d ∧ d < L)
    (large : ∀ q ∈ actual.map Prod.fst ++ later, L ≤ q)
    (prime : ∀ q ∈ actual.map Prod.fst ++ later, ∀ d, d ∣ q → d=1 ∨ d=q)
    (ledger : (actual.map Prod.snd).prod * remaining ∣
      tags.prod * ((actual.map Prod.fst).prod * later.prod)) :
    ∃ chosen ∈ WitegFiniteAbundance.admissibleChoices tags.prod candidates,
      chosen.Perm actual ∧ (kept tags chosen).1 = 1 ∧
      remaining ∣ (nextTags tags chosen).prod * later.prod ∧
      ∀ q ∈ nextTags tags chosen, q ∈ actual.map Prod.fst ∨ q ∈ tags := by
  obtain ⟨chosen, choice, perm, inv⟩ :=
    WitegChoiceCoverage.child_exists distinct covered small large prime ledger
  have affordable : (chosen.map Prod.snd).prod ∣ tags.prod :=
    of_decide_eq_true (List.mem_filter.mp choice).2
  have divides : tags.prod / (chosen.map Prod.snd).prod ∣ tags.prod :=
    ⟨_, by rw [Nat.mul_comm, Nat.mul_div_cancel' affordable]⟩
  obtain ⟨one, prod, sub⟩ := WitegTagConsume.consume_exact tagpos tagprime divides
  change (kept tags chosen).1 = 1 at one
  change (kept tags chosen).2.prod = _ at prod
  change (kept tags chosen).2.reverse.Sublist tags at sub
  refine ⟨chosen, choice, perm, one, ?_, ?_⟩
  · have sorted := prod_perm (List.mergeSort_perm (chosen.map Prod.fst ++ (kept tags chosen).2) (fun a b => decide (a ≤ b)))
    unfold nextTags
    rw [sorted, List.prod_append, prod, Nat.mul_comm (chosen.map Prod.fst).prod]
    exact inv
  · intro q hq
    rw [nextTags, List.mem_mergeSort, List.mem_append] at hq
    rcases hq with fresh | old
    · exact Or.inl ((perm.map Prod.fst).mem_iff.mp fresh)
    · exact Or.inr (sub.subset (by simpa using old))
end WitegChildState
end

section
namespace WitegBalancedChild
open WitegForest WitegBalance WitegChildState
private theorem next_distinct {tags pending later : List Nat} {chosen actual : List (Nat × Nat)}
    (pool : (tags ++ pending).Nodup) (slab : pending.Perm (actual.map Prod.fst ++ later))
    (choice : chosen.Perm actual) (retained : (kept tags chosen).2.reverse.Sublist tags) :
    (nextTags tags chosen ++ later).Nodup := by
  let ps := chosen.map Prod.fst
  let ks := (kept tags chosen).2
  have split : pending.Perm (ps ++ later) := slab.trans ((choice.map Prod.fst).symm.append_right later)
  have source := (split.append_left tags).nodup pool
  have small : (ks.reverse ++ (ps ++ later)).Nodup := (retained.append_right _).nodup source
  have forward := ((List.reverse_perm ks).append_right (ps ++ later)).nodup small
  have flipped := (List.perm_append_comm_assoc ks ps later).nodup forward
  have unsorted : ((ps ++ ks) ++ later).Nodup := by
    simpa only [List.append_assoc] using flipped
  exact ((List.mergeSort_perm (ps ++ ks) (fun x y => decide (x ≤ y))).symm.append_right later).nodup unsorted
private theorem next_sorted (tags : List Nat) (chosen : List (Nat × Nat)) :
    (nextTags tags chosen).Pairwise (· ≤ ·) := by
  have trans (a b c : Nat) (ab : decide (a ≤ b) = true) (bc : decide (b ≤ c) = true) :
      decide (a ≤ c) = true := decide_eq_true (Nat.le_trans (of_decide_eq_true ab) (of_decide_eq_true bc))
  have total (a b : Nat) : (decide (a ≤ b) || decide (b ≤ a)) = true := by
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    exact Nat.le_total a b
  simpa only [nextTags, decide_eq_true_eq] using
    List.pairwise_mergeSort trans total (chosen.map Prod.fst ++ (kept tags chosen).2)
theorem exists_child {tags pending later : List Nat} {actual candidates : List (Nat × Nat)}
    {L remaining m d a b : Nat} {r : Fraction}
    (parent : Balanced r pending m d a b) (pool : (tags ++ pending).Nodup)
    (slab : pending.Perm (actual.map Prod.fst ++ later))
    (tagpos : ∀ q ∈ tags, 0 < q)
    (tagprime : ∀ q ∈ tags, ∀ t, t ∣ q → t=1 ∨ t=q)
    (distinct : actual.Nodup) (covered : actual ⊆ candidates)
    (small : ∀ t ∈ actual.map Prod.snd, 0 < t ∧ t < L)
    (large : ∀ q ∈ actual.map Prod.fst ++ later, L ≤ q)
    (prime : ∀ q ∈ actual.map Prod.fst ++ later, ∀ t, t ∣ q → t=1 ∨ t=q)
    (ledger : (actual.map Prod.snd).prod * remaining ∣
      tags.prod * ((actual.map Prod.fst).prod * later.prod)) :
    ∃ chosen ∈ WitegFiniteAbundance.admissibleChoices tags.prod candidates,
      chosen.Perm actual ∧ (kept tags chosen).1 = 1 ∧
      remaining ∣ (nextTags tags chosen).prod * later.prod ∧
      (nextTags tags chosen).Pairwise (· ≤ ·) ∧ (nextTags tags chosen ++ later).Nodup ∧
      (∀ q ∈ nextTags tags chosen, q ∈ actual.map Prod.fst ∨ q ∈ tags) ∧
      Balanced (r.mul (Fraction.product ((chosen.map Prod.fst).map donorFactor))) later m d a b := by
  obtain ⟨chosen,hchosen,hperm,one,paid,origin⟩ :=
    represents_slab tagpos tagprime distinct covered small large prime ledger
  have affordable : (chosen.map Prod.snd).prod ∣ tags.prod :=
    of_decide_eq_true (List.mem_filter.mp hchosen).2
  have divides : tags.prod / (chosen.map Prod.snd).prod ∣ tags.prod :=
    ⟨_, by rw [Nat.mul_comm, Nat.mul_div_cancel' affordable]⟩
  have retained := (WitegTagConsume.consume_exact tagpos tagprime divides).2.2
  exact ⟨chosen,hchosen,hperm,one,paid,next_sorted tags chosen,
    next_distinct pool slab hperm retained,origin,advance parent slab hperm⟩
end WitegBalancedChild
end

section
namespace WitegSlabPartition
open WitegBalance WitegForest WitegChildState
def slab (L : Nat) (pending : List Nat) := pending.filter (fun p => decide (p < 2*L))
def future (L : Nat) (pending : List Nat) := pending.filter (fun p => !decide (p < 2*L))
def pairs (cost : Nat → Nat) (L : Nat) (pending : List Nat) :=
  (slab L pending).map (fun p => (p,cost p))
private theorem ids (cost : Nat → Nat) (L : Nat) (pending : List Nat) :
    (pairs cost L pending).map Prod.fst = slab L pending := by
  simp only [pairs,List.map_map,Function.comp_def,List.map_id_fun',id_eq]
private theorem costs (cost : Nat → Nat) (L : Nat) (pending : List Nat) :
    (pairs cost L pending).map Prod.snd = (slab L pending).map cost := by
  simp only [pairs,List.map_map,Function.comp_def]
private theorem split (L : Nat) (pending : List Nat) :
    pending.Perm (slab L pending ++ future L pending) := (List.filter_append_perm _ _).symm
private theorem prod_perm {xs ys : List Nat} (h : xs.Perm ys) : xs.prod = ys.prod := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp only [List.prod_cons, ih]
  | swap x y xs => simp only [List.prod_cons]; ac_rfl
  | trans _ _ ih jh => exact ih.trans jh
theorem partition_ledger (cost : Nat → Nat) (L : Nat) {tags pending : List Nat}
    (parent : (pending.map cost).prod ∣ tags.prod * pending.prod) :
    ((pairs cost L pending).map Prod.snd).prod * ((future L pending).map cost).prod ∣
      tags.prod * (((pairs cost L pending).map Prod.fst).prod * (future L pending).prod) := by
  have perm := split L pending
  rw [prod_perm (perm.map cost),List.map_append,List.prod_append,prod_perm perm,List.prod_append] at parent
  simpa only [ids,costs] using parent
theorem cost_lt {p d v k L : Nat} (evenL : L % 2 = 0) (hi : p < 2*L)
    (hk : 0 < k) (odd : (v*d) % 2 = 1) (form : p+1 = 2^k * (v*d)) :
    0 < d ∧ d < L := by
  have dv : 0 < d := by
    by_cases e : d = 0
    · rw [e,Nat.mul_zero] at odd; omega
    · exact Nat.pos_of_ne_zero e
  have vv : 0 < v := by
    by_cases e : v = 0
    · rw [e,Nat.zero_mul] at odd; omega
    · exact Nat.pos_of_ne_zero e
  have bound := WitegFiniteAbundance.odd_part_lt_slab hk evenL odd form hi
  exact ⟨dv,Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left d vv) bound⟩
theorem advance (cost : Nat → Nat) {tags pending : List Nat} {candidates : List (Nat × Nat)}
    {L m d a b : Nat} {r : Fraction} (evenL : L % 2 = 0)
    (balance : Balanced r pending m d a b)
    (pool : (tags ++ pending).Nodup) (sorted : pending.Pairwise (· < ·))
    (resources : ∀ q ∈ tags ++ pending, 0 < q ∧ ∀ t, t ∣ q → t=1 ∨ t=q)
    (parent : (pending.map cost).prod ∣ tags.prod*pending.prod)
    (ground : ∀ p ∈ pending, L ≤ p ∧ ∃ k v, 0 < k ∧
      (v*cost p) % 2 = 1 ∧ p+1 = 2^k*(v*cost p))
    (coverage : ∀ p ∈ pending, p < 2*L → (p,cost p) ∈ candidates) :
    let later := future L pending
    ∃ chosen ∈ WitegFiniteAbundance.admissibleChoices tags.prod candidates,
      chosen.Perm (pairs cost L pending) ∧ (kept tags chosen).1 = 1 ∧
      (later.map cost).prod ∣ (nextTags tags chosen).prod * later.prod ∧
      (nextTags tags chosen).Pairwise (· ≤ ·) ∧ (nextTags tags chosen ++ later).Nodup ∧
      (∀ q ∈ nextTags tags chosen ++ later, 0 < q ∧ ∀ t, t ∣ q → t=1 ∨ t=q) ∧
      later.Pairwise (· < ·) ∧ (∀ p ∈ later, p ∈ pending ∧ 2*L ≤ p) ∧
      Balanced (r.mul (Fraction.product ((chosen.map Prod.fst).map donorFactor))) later m d a b := by
  let actual := pairs cost L pending
  let later := future L pending
  have part : pending.Perm (actual.map Prod.fst ++ later) := by
    simpa only [actual,later,ids] using split L pending
  have actual_mem {p : Nat} (h : p ∈ slab L pending) : p ∈ pending ∧ p < 2*L :=
    ⟨(List.mem_filter.mp h).1,of_decide_eq_true (List.mem_filter.mp h).2⟩
  have tail_mem (p : Nat) (hp : p ∈ later) : p ∈ pending ∧ 2*L ≤ p := by
    have h := List.mem_filter.mp hp
    exact ⟨h.1,by simpa using h.2⟩
  have original := (List.nodup_append.mp pool).2.1
  have slab_fresh : (slab L pending).Nodup := List.filter_sublist.nodup original
  have inject : Function.Injective (fun p : Nat => (p,cost p)) := by
    intro a b h
    exact congrArg Prod.fst h
  have dist : actual.Nodup := slab_fresh.map inject
  have covered : actual ⊆ candidates := by
    intro x hx
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
    obtain ⟨pv,ph⟩ := actual_mem hp
    exact coverage p pv ph
  have small (t : Nat) (ht : t ∈ actual.map Prod.snd) : 0 < t ∧ t < L := by
    rw [show actual.map Prod.snd = (slab L pending).map cost from costs _ _ _] at ht
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ht
    obtain ⟨pv,ph⟩ := actual_mem hp
    obtain ⟨_,k,v,hk,odd,form⟩ := ground p pv
    exact cost_lt evenL ph hk odd form
  have res (q : Nat) (hq : q ∈ pending) := resources q (List.mem_append_right _ hq)
  obtain ⟨chosen,mem,perm,one,ledger,order,nodup,origin,bal⟩ :=
    WitegBalancedChild.exists_child balance pool part
      (fun q hq => (resources q (List.mem_append_left _ hq)).1)
      (fun q hq => (resources q (List.mem_append_left _ hq)).2)
      dist covered small (fun q hq => (ground q (part.mem_iff.mpr hq)).1)
      (fun q hq => (res q (part.mem_iff.mpr hq)).2) (partition_ledger cost L parent)
  refine ⟨chosen,mem,perm,one,ledger,order,nodup,?_,sorted.filter _,tail_mem,bal⟩
  intro q hq
  rcases List.mem_append.mp hq with tagged | futureMember
  · rcases origin q tagged with fresh | old
    · exact res q (part.mem_iff.mpr (List.mem_append_left _ fresh))
    · exact resources q (List.mem_append_left _ old)
  · exact res q (tail_mem q futureMember).1
end WitegSlabPartition
end

section
namespace WitegCoveredSlab
open WitegBalance WitegForest WitegChildState
private theorem mem_dvd {p : Nat} {xs : List Nat} (hp : p ∈ xs) : p ∣ xs.prod := by
  induction xs with
  | nil => simp at hp
  | cons x xs ih =>
    rcases List.mem_cons.mp hp with h|h
    · subst x; exact Nat.dvd_mul_right _ _
    · exact Nat.dvd_trans (ih h) (Nat.dvd_mul_left _ _)
theorem below_z {p k i j c w z L Z : Nat} (hp : 3 < p) (hk : 0 < k)
    (prime : ∀ t, t ∣ p → t=1 ∨ t=p) (hi : p < 2*L) (zlo : Z ≤ z)
    (cut : L < Z ∨ (z%3=2 ∧ 2*L ≤ 4*Z-1))
    (form : p+1 = 2^k * (w^i * (z^j*c))) : j = 0 := by
  cases j with
  | zero => rfl
  | succ j =>
    cases k with
    | zero => omega
    | succ k =>
      have supply : 2*z ∣ p+1 := by
        refine ⟨2^k*(w^i*(z^j*c)),?_⟩
        rw [form,Nat.pow_succ 2,Nat.pow_succ z]
        ac_rfl
      rcases cut with ordinary | ⟨residue,extended⟩
      · have lower := Nat.le_of_dvd (Nat.succ_pos p) supply
        omega
      · have lower := WitegDonorFilter.large_z_donor hp residue prime supply
        omega
theorem candidates (cost : Nat → Nat) {tags pending : List Nat} {w z L Z : Nat}
    (evenL : L%2=0) (largeL : 3 < L) (hw : 2 ≤ w) (zlo : Z ≤ z)
    (cut : L < Z ∨ (z%3=2 ∧ 2*L ≤ 4*Z-1))
    (resources : ∀ q ∈ tags ++ pending, 0 < q ∧ ∀ t, t ∣ q → t=1 ∨ t=q)
    (ledger : (pending.map cost).prod ∣ tags.prod*pending.prod)
    (ground : ∀ p ∈ pending, L ≤ p ∧ WitegDonorFilter.permitted w p = true ∧
      ∃ k i j, 0 < k ∧ (w^i*(z^j*cost p))%2=1 ∧ p+1=2^k*(w^i*(z^j*cost p))) :
    ∀ p ∈ pending, p < 2*L → (p,cost p) ∈
      WitegFiniteAbundance.slabCandidates L w tags (WitegDonorFilter.permitted w) := by
  intro p hp hi
  obtain ⟨lo,permitted,k,i,j,hk,odd,form⟩ := ground p hp
  have prime := (resources p (List.mem_append_right _ hp)).2
  have jzero := below_z (by omega : 3 < p) hk prime hi zlo cut form
  have trueOdd : (w^i*cost p)%2=1 := by simpa only [jzero,Nat.pow_zero,Nat.one_mul] using odd
  have trueForm : p+1=2^k*(w^i*cost p) := by simpa only [jzero,Nat.pow_zero,Nat.one_mul] using form
  have small := WitegSlabPartition.cost_lt evenL hi hk trueOdd trueForm
  have independent : Nat.Coprime (cost p) pending.prod := by
    have h := WitegFiniteAbundance.costs_coprime_vertices (L := L) (costs := [cost p])
      (vertices := pending) (by simpa using small) (fun q hq => (ground q hq).1)
      (fun q hq => (resources q (List.mem_append_right _ hq)).2)
    simpa using h
  have charge := mem_dvd (List.mem_map.mpr ⟨p,hp,rfl⟩ : cost p ∈ pending.map cost)
  exact WitegFiniteAbundance.slabCandidates_complete evenL hw small.1 hk trueOdd trueForm lo hi
    permitted (fun q hq => (resources q (List.mem_append_left _ hq)).1)
    (fun q hq => (resources q (List.mem_append_left _ hq)).2)
    (independent.dvd_of_dvd_mul_right (Nat.dvd_trans charge ledger))
theorem advance (cost : Nat → Nat) {tags pending : List Nat} {w z L Z m d a b : Nat} {r : Fraction}
    (evenL : L%2=0) (largeL : 3 < L) (hw : 2 ≤ w) (zlo : Z ≤ z)
    (cut : L < Z ∨ (z%3=2 ∧ 2*L ≤ 4*Z-1))
    (balance : Balanced r pending m d a b)
    (pool : (tags ++ pending).Nodup) (sorted : pending.Pairwise (· < ·))
    (resources : ∀ q ∈ tags ++ pending, 0 < q ∧ ∀ t, t ∣ q → t=1 ∨ t=q)
    (ledger : (pending.map cost).prod ∣ tags.prod*pending.prod)
    (ground : ∀ p ∈ pending, L ≤ p ∧ WitegDonorFilter.permitted w p = true ∧
      ∃ k i j, 0 < k ∧ (w^i*(z^j*cost p))%2=1 ∧ p+1=2^k*(w^i*(z^j*cost p))) :
    let later := WitegSlabPartition.future L pending
    let cs := WitegFiniteAbundance.slabCandidates L w tags (WitegDonorFilter.permitted w)
    ∃ chosen ∈ WitegFiniteAbundance.admissibleChoices tags.prod cs,
      chosen.Perm (WitegSlabPartition.pairs cost L pending) ∧ (kept tags chosen).1 = 1 ∧
      (later.map cost).prod ∣ (nextTags tags chosen).prod * later.prod ∧
      (nextTags tags chosen).Pairwise (· ≤ ·) ∧ (nextTags tags chosen ++ later).Nodup ∧
      (∀ q ∈ nextTags tags chosen ++ later, 0 < q ∧ ∀ t, t ∣ q → t=1 ∨ t=q) ∧
      later.Pairwise (· < ·) ∧ (∀ p ∈ later, p ∈ pending ∧ 2*L ≤ p) ∧
      Balanced (r.mul (Fraction.product ((chosen.map Prod.fst).map donorFactor))) later m d a b := by
  apply WitegSlabPartition.advance cost evenL balance pool sorted resources ledger
  · intro p hp
    obtain ⟨lo,_,k,i,j,hk,odd,form⟩ := ground p hp
    exact ⟨lo,k,w^i*z^j,hk,by simpa only [Nat.mul_assoc] using odd,
      by simpa only [Nat.mul_assoc] using form⟩
  · exact candidates cost evenL largeL hw zlo cut resources ledger ground
end WitegCoveredSlab
end

section
namespace WitegSlabJump
private theorem product_le_shifted (xs : List Nat) :
    xs.prod ≤ (xs.map Nat.succ).prod := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons p xs ih => exact Nat.mul_le_mul (Nat.le_succ p) ih
theorem strict_of_balance {x y a b : Nat} {xs : List Nat} (hx : 0 < x)
    (ha : b < a) (positive : ∀ p ∈ xs, 0 < p)
    (balance : x * a * (xs.map Nat.succ).prod = y * b * xs.prod) : x < y := by
  have hp := List.prod_pos_iff_forall_pos_nat.mpr positive
  have h₁ : x * b * xs.prod < x * a * xs.prod :=
    Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left ha hx) hp
  have h₂ : x * a * xs.prod ≤ x * a * (xs.map Nat.succ).prod :=
    Nat.mul_le_mul_left _ (product_le_shifted xs)
  have h : x * b * xs.prod < y * b * xs.prod := by
    rw [← balance]
    exact Nat.lt_of_lt_of_le h₁ h₂
  exact Nat.lt_of_mul_lt_mul_right (Nat.lt_of_mul_lt_mul_right h)
theorem factor_strict_of_balance {x y a b p : Nat} {xs : List Nat}
    (hx : 0 < x) (ha : b < a) (positive : ∀ q ∈ xs, 0 < q)
    (balance : x * a * (xs.map Nat.succ).prod = y * b * xs.prod) (mem : p ∈ xs) :
    x * (p+1) < y * p := by
  obtain ⟨before, after, rfl⟩ := List.append_of_mem mem
  apply strict_of_balance (xs := before ++ after) (a := a) (b := b)
    (Nat.mul_pos hx (Nat.succ_pos _)) ha
  · intro q hq
    apply positive q
    simpa only [List.mem_append, List.mem_cons] using
      (List.mem_append.mp hq).imp_right (fun h => Or.inr h)
  · simp only [List.map_append, List.map_cons, List.prod_append, List.prod_cons] at balance ⊢
    simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using balance
theorem covers_remaining {L x y a b : Nat} {xs : List Nat}
    (hx : 0 < x) (ha : b < a) (positive : ∀ p ∈ xs, 0 < p)
    (lower : ∀ p ∈ xs, L ≤ p)
    (balance : x * a * (xs.map Nat.succ).prod = y * b * xs.prod) :
    ∀ p ∈ xs, jump L x y ≤ p := by
  intro p hp
  have below := strict_of_balance hx ha positive balance
  have fits := factor_strict_of_balance hx ha positive balance hp
  have cutoff := WitegFiniteAbundance.abundance_gap_minimum below fits
  have dyadic := Nat.log2_self_le (Nat.succ_ne_zero (x / (y - x)))
  exact Nat.max_le.mpr ⟨lower p hp, Nat.le_trans dyadic cutoff⟩
end WitegSlabJump
end

section
namespace WitegBalanceJump
open WitegForest WitegBalance
theorem even_cutoff {L x y : Nat} (lo : 2 ≤ L) (even : L%2=0) :
    WitegSlabJump.jump L x y % 2 = 0 := by
  unfold WitegSlabJump.jump
  generalize (x / (y-x) + 1).log2 = k
  cases k with
  | zero =>
    rw [Nat.pow_zero,Nat.max_eq_left (by omega)]
    exact even
  | succ k =>
    rw [Nat.pow_succ]
    rcases Nat.le_total (2^k*2) L with h | h
    · rw [Nat.max_eq_left h]; exact even
    · rw [Nat.max_eq_right h]
      exact Nat.mod_eq_zero_of_dvd (Nat.dvd_mul_left _ _)
theorem covers {r : Fraction} {pending : List Nat} {m d a b L : Nat}
    (h : Balanced r pending m d a b) (strict : d < m) (targetPos : 0 < a)
    (lower : ∀ p ∈ pending, L ≤ p) :
    ∀ p ∈ pending, WitegSlabJump.jump L (r.num*b) (r.den*a) ≤ p := by
  have ppos := List.prod_pos_iff_forall_pos_nat.mpr h.positive
  have right := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos targetPos h.denominator) ppos) h.ratio.stored_pos
  have ratioPos : 0 < r.num := by
    by_cases e : r.num = 0
    · have eq := h.ratio.cross
      rw [e,Nat.zero_mul] at eq
      omega
    · exact Nat.pos_of_ne_zero e
  apply WitegSlabJump.covers_remaining (Nat.mul_pos ratioPos h.targetDenominator) strict h.positive lower
  simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using WitegBalance.cross h
end WitegBalanceJump
end

section
namespace WitegGenuineDispatch
open WitegForest WitegBalance WitegChildState WitegTreeTraversal
structure Live (c : Config) (z m d : Nat) (cost : Nat → Nat) (s : State) (pending : List Nat) : Prop where
  large : 3 < s.lower
  even : s.lower%2=0
  balance : Balanced s.ratio pending m d target.num target.den
  pool : (s.tags ++ pending).Nodup
  sorted : pending.Pairwise (· < ·)
  resources : ∀ q ∈ s.tags ++ pending, 0 < q ∧ ∀ t, t ∣ q → t=1 ∨ t=q
  sizes : ∀ q ∈ s.tags ++ pending, 2 ≤ q
  ledger : (pending.map cost).prod ∣ s.tags.prod*pending.prod
  ground : ∀ p ∈ pending, s.lower ≤ p ∧ WitegDonorFilter.permitted c.w p = true ∧
    ∃ k i j, 0 < k ∧ (c.w^i*(z^j*cost p))%2=1 ∧ p+1=2^k*(c.w^i*(z^j*cost p))
abbrev lowerAt (s : State) :=
  WitegSlabJump.jump s.lower (s.ratio.num*target.den) (s.ratio.den*target.num)
private def child (s : State) (L : Nat) (chosen : List Pair) : State :=
  ⟨2*L,nextTags s.tags chosen,s.ratio.mul (Fraction.product ((chosen.map Prod.fst).map factor))⟩
private def entry (s : State) (L : Nat) (chosen : List Pair) : Option State :=
  let (rem, keep) := kept s.tags chosen
  let ps := chosen.map Prod.fst
  if rem != 1 then none else
    some ⟨2*L,(ps ++ keep).mergeSort,s.ratio.mul (Fraction.product (ps.map factor))⟩
private theorem successful {s : State} {L : Nat} {chosen : List Pair}
    (one : (kept s.tags chosen).1 = 1) : entry s L chosen = some (child s L chosen) := by
  cases he : kept s.tags chosen with
  | mk rem keep =>
    have hr : rem = 1 := by simpa only [he] using one
    subst rem
    simp only [entry,child,nextTags,he]
    rfl
private theorem expansion {c : Config} {s : State} {cs : List (Option State)}
    (branch : dispatch c s = .children cs) :
    (¬ (if c.residue then 2*lowerAt s > 4*c.Z-1 else lowerAt s ≥ c.Z)) ∧
    cs = ((WitegFiniteAbundance.admissibleChoices s.tags.prod
      (candidates c (lowerAt s) s.tags)).map (entry s (lowerAt s))) := by
  change (if !s.ratio.lt target then .lower else
    if (Fraction.product [s.ratio,c.base,terminalCap c (lowerAt s),capacity c (lowerAt s) s.tags]).lt target then .upper else
    if (if c.residue then 2*lowerAt s > 4*c.Z-1 else lowerAt s ≥ c.Z) then .cutoff else
    .children ((WitegFiniteAbundance.admissibleChoices s.tags.prod
      (candidates c (lowerAt s) s.tags)).map (entry s (lowerAt s)))) =
      WitegTreeTraversal.Decision.children cs at branch
  split at branch
  · cases branch
  · split at branch
    · cases branch
    · by_cases hit : (if c.residue then 2*lowerAt s > 4*c.Z-1 else lowerAt s ≥ c.Z)
      · rw [if_pos hit] at branch
        cases branch
      · rw [if_neg hit] at branch
        exact ⟨hit,(WitegTreeTraversal.Decision.children.inj branch).symm⟩
theorem next_sizes {tags : List Nat} {chosen : List Pair}
    (old : ∀ p ∈ tags, 2 ≤ p) (fresh : ∀ p ∈ chosen.map Prod.fst, 2 ≤ p)
    (prime : ∀ q ∈ tags, ∀ t, t ∣ q → t=1 ∨ t=q)
    (paid : (chosen.map Prod.snd).prod ∣ tags.prod) :
    ∀ q ∈ nextTags tags chosen, 2 ≤ q := by
  have quotient : tags.prod / (chosen.map Prod.snd).prod ∣ tags.prod :=
    ⟨_, by rw [Nat.mul_comm,Nat.mul_div_cancel' paid]⟩
  have keptSub := (WitegTagConsume.consume_exact
    (fun q hq => Nat.lt_of_lt_of_le (by decide : 0 < 2) (old q hq)) prime quotient).2.2
  intro q hq
  rw [nextTags,List.mem_mergeSort,List.mem_append] at hq
  rcases hq with processed | keptMem
  · exact fresh q processed
  · exact old q (keptSub.subset (by simpa using keptMem))
theorem selected_parent {chosen : List Pair} {L : Nat} {cost : Nat → Nat} {pending : List Nat}
    (h : chosen.Perm (WitegSlabPartition.pairs cost L pending)) {p : Nat}
    (mem : p ∈ chosen.map Prod.fst) : p ∈ pending := by
  have hq := (h.map Prod.fst).mem_iff.mp mem
  simp only [WitegSlabPartition.pairs,List.map_map,Function.comp_def,List.map_id_fun',id_eq] at hq
  exact (List.mem_filter.mp hq).1
theorem child_exists {c : Config} {z m d : Nat} {cost : Nat → Nat} {s : State}
    {pending : List Nat} {cs : List (Option State)}
    (live : Live c z m d cost s pending) (strict : d < m) (hw : 2 ≤ c.w)
    (zlo : c.Z ≤ z) (residue : c.residue = true → z%3=2)
    (expanded : dispatch c s = .children cs) :
    ∃ t, some t ∈ cs ∧ t.lower = 2*lowerAt s ∧ t.tags.Pairwise (· ≤ ·) ∧
      Live c z m d cost t (WitegSlabPartition.future (lowerAt s) pending) := by
  let L := lowerAt s
  have old : s.lower ≤ L := Nat.le_max_left ..
  have newLarge : 3 < L := Nat.lt_of_lt_of_le live.large old
  have newEven : L%2=0 := WitegBalanceJump.even_cutoff (by have := live.large; omega) live.even
  have lower : ∀ p ∈ pending, L ≤ p := WitegBalanceJump.covers live.balance strict
    (by decide) (fun p hp => (live.ground p hp).1)
  obtain ⟨before,list⟩ := expansion expanded
  have cut : L<c.Z ∨ (z%3=2 ∧ 2*L ≤ 4*c.Z-1) := by
    cases mode : c.residue with
    | false => exact Or.inl (by simpa only [mode,Bool.false_eq_true,↓reduceIte,Nat.not_le] using before)
    | true => exact Or.inr ⟨residue mode, by simpa only [mode,↓reduceIte,Nat.not_lt] using before⟩
  obtain ⟨chosen,mem,perm,one,ledger,order,pool,resources,sorted,futureMember,balance⟩ :=
    WitegCoveredSlab.advance cost newEven newLarge hw zlo cut live.balance live.pool live.sorted
      live.resources live.ledger (fun p hp => ⟨lower p hp,(live.ground p hp).2⟩)
  refine ⟨child s L chosen,?_,rfl,order,?_⟩
  · rw [list]
    exact List.mem_map.mpr ⟨chosen,mem,successful one⟩
  · refine ⟨by change 3 < 2*L; omega, by change (2*L)%2=0; omega, balance,pool,sorted,
      resources,?_,ledger,?_⟩
    · intro q hq
      rcases List.mem_append.mp hq with tag | later
      · exact next_sizes (fun p hp => live.sizes p (List.mem_append_left _ hp))
          (fun p hp => live.sizes p (List.mem_append_right _ (selected_parent perm hp)))
          (fun p hp => (live.resources p (List.mem_append_left _ hp)).2)
          (of_decide_eq_true (List.mem_filter.mp mem).2) q tag
      · exact live.sizes q (List.mem_append_right _ (futureMember q later).1)
    · intro p hp
      obtain ⟨parentMem,nextBound⟩ := futureMember p hp
      exact ⟨nextBound,(live.ground p parentMem).2⟩
end WitegGenuineDispatch
end

section
namespace WitegRegisteredLive
open WitegForest WitegGenuineDispatch
theorem initial {n w z : ℕ} (c : Config) (base : c.w=w) (unit : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ q, q.Prime ∧ q ≠ 2 ∧ q^2 ∣ n ↔ q=w ∨ q=z)
    (wlo : 2100 ≤ w) (whi : w ≤ 24989) (zlo : 54525953 ≤ z)
    (forced : ∀ q ∈ ([3,5,7,19,31,223,607] : List ℕ), q ∣ n)
    (small : ∀ q, q.Prime → q ∣ n → q < 2100 →
      q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 ∨ q=223 ∨ q=607)
    (binary : 128 ≤ padicValNat 2 n) :
    let u := 2^n.factorization 2
    let v := w^n.factorization w
    let t := z^n.factorization z
    Live c z ((u+1)*(v+1)*(t+1)) (u*v*t) (fun p => OrdinaryProduct.strip w z (p+1))
      ⟨2048,[31,223,607],Fraction.one⟩ (WitegRegisteredStart.pending n w z) := by
  obtain ⟨sorted,distinct,prime,ledger,actual⟩ :=
    WitegRegisteredStart.initial_state unit rep wlo whi zlo forced small binary
  obtain ⟨_,hw2,_⟩ := (rep w).mpr (Or.inl rfl)
  obtain ⟨_,hz2,_⟩ := (rep z).mpr (Or.inr rfl)
  have hzw : z ≠ w := by omega
  refine ⟨by decide,by decide,WitegRegisteredBalance.from_registered unit rep wlo whi zlo forced binary,
    distinct,sorted.pairwise,?_,?_,ledger,?_⟩
  · intro q hq
    exact ⟨(prime q hq).1.pos,fun t => (Nat.dvd_prime (prime q hq).1).mp⟩
  · exact fun q hq => (prime q hq).1.two_le
  · intro p hp
    obtain ⟨lo,even,_,_,allowed⟩ := actual p hp
    obtain ⟨hk,odd,form⟩ := WitegStripSupport.split_successor hw2 hz2 hzw even
    rw [base]
    exact ⟨(by decide : 2048 ≤ 2100).trans lo,allowed,(p+1).factorization 2,
      (p+1).factorization w,(p+1).factorization z,hk,odd,form⟩
end WitegRegisteredLive
end

section
namespace WitegForest.Fraction
theorem value_add {x y : Fraction} (hx : 0 < x.den) (hy : 0 < y.den) :
    value (x.add y) = value x + value y := by
  have h := value_eq_mkRat (add_rep (n := x.num) (d := x.den) (m := y.num) (f := y.den)
    ⟨hx,hx,rfl⟩ ⟨hy,hy,rfl⟩)
  unfold value at *
  simpa only [Rat.mkRat_add_mkRat _ _ (Nat.ne_of_gt hx) (Nat.ne_of_gt hy),
    Int.natCast_add,Int.natCast_mul] using h
theorem value_sub {x y : Fraction} (hx : 0 < x.den) (hy : 0 < y.den)
    (order : y.num*x.den ≤ x.num*y.den) : value (x.sub y) = value x - value y := by
  rw [value_eq_mkRat (sub_rep (n := x.num) (d := x.den) (m := y.num) (f := y.den)
    ⟨hx,hx,rfl⟩ ⟨hy,hy,rfl⟩)]
  have xi : (x.den : Int) ≠ 0 := by omega
  have yi : (y.den : Int) ≠ 0 := by omega
  simp only [value, ← Rat.divInt_ofNat, Rat.divInt_sub_divInt _ _ xi yi,
    Int.ofNat_sub order, Int.natCast_mul]
def reciprocalSum : List Nat → Rat
  | [] => 0
  | p :: ps => value ⟨1,p⟩ + reciprocalSum ps
theorem inverse_fold (xs : List Nat) (acc : Fraction)
    (positive : ∀ p ∈ xs, 0 < p) (init : 0 < acc.den) :
    let out := xs.foldl (fun x p => x.add ⟨1,p⟩) acc
    0 < out.den ∧ value out = value acc + reciprocalSum xs := by
  induction xs generalizing acc with
  | nil => simp [reciprocalSum,init]
  | cons p ps ih =>
    have hp : 0 < p := positive p (by simp)
    have h := ih (acc.add ⟨1,p⟩) (fun q hq => positive q (List.mem_cons_of_mem _ hq))
      (add_rep (n := acc.num) (d := acc.den) (m := 1) (f := p)
        ⟨init,init,rfl⟩ ⟨hp,hp,rfl⟩).stored_pos
    simpa only [List.foldl_cons, reciprocalSum, value_add init (show 0 < (⟨1,p⟩ : Fraction).den from hp), Rat.add_assoc] using h
end WitegForest.Fraction
end

section
namespace WitegForest.Fraction
def tailMultiplier (tail : Fraction) : Fraction := ⟨tail.den, tail.den - tail.num⟩
theorem tailMultiplier_value {tail : Fraction} (small : tail.lt one = true) :
    0 < (tailMultiplier tail).den ∧
      value (tailMultiplier tail) = (1 - value tail)⁻¹ := by
  have h : tail.num < tail.den := by simpa [lt,one] using small
  have hd : (tail.den : Int) ≠ 0 := by omega
  have diff : ((tail.den-tail.num : Nat) : Int) = (tail.den : Int) - tail.num :=
    Int.ofNat_sub (Nat.le_of_lt h)
  have unit : (1 : Rat) = Rat.divInt 1 1 := by decide +kernel
  have rem : (1 : Rat) - value tail = Rat.divInt (tail.den-tail.num : Int) tail.den := by
    rw [unit,value,← Rat.divInt_ofNat, Rat.divInt_sub_divInt _ _ (by decide) hd]
    simp only [Int.one_mul, Int.mul_one]
  refine ⟨by change 0 < tail.den-tail.num; omega, ?_⟩
  rw [rem, Rat.inv_divInt]
  change mkRat (tail.den : Int) (tail.den-tail.num) =
    Rat.divInt tail.den ((tail.den : Int)-tail.num)
  rw [← diff, Rat.divInt_ofNat]
end WitegForest.Fraction
end

section
namespace WitegForest.ConfigBudget
open WitegForest Fraction
def kLimit (Z : Nat) := max 100 (Z.log2+13)
def iLimit (w Z : Nat) := max 5 ((Z.log2+13)/w.log2)
def powers (w Z : Nat) := (List.range (iLimit w Z+1)).map (w ^ ·)
def inverseSum (w Z : Nat) : Fraction :=
  (powers w Z).foldl (fun a p => a.add ⟨1,p⟩) ⟨0,1⟩
def infinite (w : Nat) : Fraction := ⟨w,w-1⟩
def raw (w Z : Nat) : Fraction :=
  ((⟨2*w,(w-1)*(Z-1)⟩ : Fraction).add
    ((⟨2,1⟩ : Fraction).mul ((infinite w).sub (inverseSum w Z)))).add
    ((⟨2,2^(kLimit Z)⟩ : Fraction).mul (inverseSum w Z))
def correction (Z : Nat) : Mode → Fraction
  | .ordinary => ⟨0,1⟩
  | .parity => ⟨4,3*Z⟩
  | .sixHoles => ⟨1365,1024*Z⟩
theorem valid_iff (w e : Nat) (mode : Mode) :
    (makeConfig w e mode).valid = true ↔
      1 < w ∧ 1 < 2^e ∧ ((infinite w).lt (inverseSum w (2^e))) = false ∧
      (correction (2^e) mode).lt (raw w (2^e)) = true ∧
      ((raw w (2^e)).sub (correction (2^e) mode)).lt one = true := by
  change (decide (w>1) && decide (2^e>1) && !((infinite w).lt (inverseSum w (2^e))) &&
    (correction (2^e) mode).lt (raw w (2^e)) &&
    ((raw w (2^e)).sub (correction (2^e) mode)).lt one) = true ↔ _
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,and_assoc]
private theorem pos_mul {a b : Fraction} (h : 0 < a.den) (h' : 0 < b.den) :
    0 < (a.mul b).den := (mul_rep (n:=a.num) (d:=a.den) (m:=b.num) (f:=b.den)
      ⟨h,h,rfl⟩ ⟨h',h',rfl⟩).stored_pos
private theorem pos_add {a b : Fraction} (h : 0 < a.den) (h' : 0 < b.den) :
    0 < (a.add b).den := (add_rep (n:=a.num) (d:=a.den) (m:=b.num) (f:=b.den)
      ⟨h,h,rfl⟩ ⟨h',h',rfl⟩).stored_pos
private theorem pos_sub {a b : Fraction} (h : 0 < a.den) (h' : 0 < b.den) :
    0 < (a.sub b).den := (sub_rep (n:=a.num) (d:=a.den) (m:=b.num) (f:=b.den)
      ⟨h,h,rfl⟩ ⟨h',h',rfl⟩).stored_pos
private theorem inverse_sum_values (w Z : Nat) (hw : 0 < w) :
    0 < (inverseSum w Z).den ∧ value (inverseSum w Z) = reciprocalSum (powers w Z) := by
  have hp (p : Nat) (h : p ∈ powers w Z) : 0 < p := by
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    exact Nat.pow_pos hw
  have r := inverse_fold (powers w Z) ⟨0,1⟩ hp (by decide)
  have z : value ⟨0,1⟩ = 0 := by decide +kernel
  simpa only [inverseSum,z,Rat.zero_add] using r
def budgetValue (w Z : Nat) : Rat :=
  value ⟨2*w,(w-1)*(Z-1)⟩ +
    value ⟨2,1⟩ * (value (infinite w) - reciprocalSum (powers w Z)) +
    value ⟨2,2^(kLimit Z)⟩ * reciprocalSum (powers w Z)
theorem corrected_budget (w e : Nat) (mode : Mode) (ok : (makeConfig w e mode).valid = true) :
    let Z := 2^e
    0 < (makeConfig w e mode).tailCap.den ∧
      value (makeConfig w e mode).tailCap =
        (1 - (budgetValue w Z - value (correction Z mode)))⁻¹ := by
  let Z := 2^e
  obtain ⟨hw,hZ,order,corr,small⟩ := (valid_iff w e mode).mp ok
  change (infinite w).lt (inverseSum w Z) = false at order
  change (correction Z mode).lt (raw w Z) = true at corr
  change ((raw w Z).sub (correction Z mode)).lt one = true at small
  have hwp : 0 < w-1 := by omega
  have hzp : 0 < Z-1 := by change 0 < 2^e-1; omega
  have hi : 0 < (infinite w).den := hwp
  obtain ⟨hs,es⟩ := inverse_sum_values w Z (by omega)
  have diffPos := pos_sub hi hs
  have a : 0 < (⟨2*w,(w-1)*(Z-1)⟩ : Fraction).den := Nat.mul_pos hwp hzp
  have b : 0 < (⟨2,1⟩ : Fraction).den := by decide
  have c : 0 < (⟨2,2^(kLimit Z)⟩ : Fraction).den := Nat.two_pow_pos _
  have rawPos : 0 < (raw w Z).den := pos_add (pos_add a (pos_mul b diffPos)) (pos_mul c hs)
  have corPos : 0 < (correction Z mode).den := by cases mode <;> simp [correction,Z]
  have o : (inverseSum w Z).num*(infinite w).den ≤ (infinite w).num*(inverseSum w Z).den := by
    simpa only [Fraction.lt,decide_eq_false_iff_not,Nat.not_lt] using order
  have oc : (correction Z mode).num*(raw w Z).den ≤ (raw w Z).num*(correction Z mode).den :=
    Nat.le_of_lt (by simpa only [Fraction.lt,decide_eq_true_eq] using corr)
  have rv : value (raw w Z) = budgetValue w Z := by
    unfold raw budgetValue
    rw [value_add (pos_add a (pos_mul b diffPos)) (pos_mul c hs),value_add a (pos_mul b diffPos),
      value_mul b diffPos,value_mul c hs,value_sub hi hs o,es]
  change 0 < (tailMultiplier ((raw w Z).sub (correction Z mode))).den ∧
    value (tailMultiplier ((raw w Z).sub (correction Z mode))) = _
  have result := tailMultiplier_value small
  rw [value_sub rawPos corPos oc,rv] at result
  exact result
end WitegForest.ConfigBudget
end

section
namespace WitegForest.BudgetGeometric
open Fraction ConfigBudget
def geom (r : Rat) : Nat → Rat
  | 0 => 0
  | n+1 => geom r n + r^n
def budget (K I : Nat) (r s : Rat) : Rat :=
  2*(1/(1-r))*(s/(1-s)) + 2*(1/(1-r)-geom r (I+1)) + 2*(1/2:Rat)^K*geom r (I+1)
private theorem pow_reciprocal (x : Rat) (n : Nat) : (1/x)^n = 1/(x^n) := by
  induction n with
  | zero => simp only [Rat.pow_zero]; decide +kernel
  | succ n ih =>
    rw [Rat.pow_succ,ih,Rat.pow_succ]
    simp only [Rat.div_def, Rat.one_mul, Rat.inv_mul_rev]
    exact Rat.mul_comm _ _
private theorem reciprocal_append (a b : List Nat) :
    reciprocalSum (a++b) = reciprocalSum a + reciprocalSum b := by
  induction a with
  | nil => exact (Rat.zero_add _).symm
  | cons v vs ih => simp only [List.cons_append,reciprocalSum,ih,Rat.add_assoc]
theorem finite_powers (w n : Nat) :
    reciprocalSum ((List.range n).map (w^·)) = geom (1/(w:Rat)) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ,List.map_append,reciprocal_append,ih,geom,pow_reciprocal]
    simp only [List.map_cons,List.map_nil,reciprocalSum,Rat.add_zero,value_eq_div,Rat.natCast_pow]
    rfl
private theorem sub_one_cast {n : Nat} (h : 1<n) : (n:Rat)-1 = ((n-1:Nat):Rat) := by
  have hn : n-1+1=n := by omega
  have hcast : ((n-1:Nat):Rat)+1=(n:Rat) := (Rat.natCast_add (n-1) 1).symm.trans (congrArg (fun k : Nat => (k:Rat)) hn)
  rw [←hcast,Rat.add_sub_cancel]
private theorem reciprocal_constants {n : Nat} (h : 1<n) :
    1/(1-1/(n:Rat))=(n:Rat)/((n-1:Nat):Rat) ∧
    (1/(n:Rat))/(1-1/(n:Rat))=1/((n-1:Nat):Rat) := by
  let x : Rat := n
  let m : Rat := (n-1:Nat)
  have xn : x ≠ 0 := fun hx => by have := Rat.natCast_eq_zero_iff.mp hx; omega
  have mn : m ≠ 0 := fun hm => by have := Rat.natCast_eq_zero_iff.mp hm; omega
  have diff : x-1=m := sub_one_cast h
  have prod : (1-1/x)*x=m := by
    rw [Rat.sub_eq_add_neg, Rat.add_mul, Rat.one_mul, Rat.neg_mul, Rat.div_mul_cancel xn]
    simpa only [Rat.sub_eq_add_neg] using diff
  have inv : (1-1/x)⁻¹=x/m := by
    apply Rat.inv_eq_of_mul_eq_one
    rw [Rat.div_def x m, ← Rat.mul_assoc,prod, Rat.mul_inv_cancel m mn]
  constructor
  · change 1/(1-1/x) = x/m
    rw [Rat.div_def,Rat.one_mul,inv]
  · change (1/x)/(1-1/x) = 1/m
    rw [Rat.div_def _ (1-1/x),inv,Rat.div_def x m,←Rat.mul_assoc,Rat.div_mul_cancel xn,Rat.div_def]
def explicitBudget (w Z K I : Nat) : Rat :=
  let s := reciprocalSum ((List.range (I+1)).map (w^·))
  value ⟨2*w,(w-1)*(Z-1)⟩ + value ⟨2,1⟩*(value ⟨w,w-1⟩-s) + value ⟨2,2^K⟩*s
theorem explicit_eq {w Z : Nat} (hw : 1<w) (hZ : 1<Z) (K I : Nat) :
    explicitBudget w Z K I = budget K I (1/(w:Rat)) (1/(Z:Rat)) := by
  unfold explicitBudget budget
  rw [finite_powers,(reciprocal_constants hw).1,(reciprocal_constants hZ).2,pow_reciprocal]
  have invone : (1:Rat)⁻¹=1 := by decide +kernel
  simp only [value_eq_div,Rat.natCast_mul,Rat.natCast_pow,Rat.div_def,
    Rat.natCast_ofNat,Rat.inv_mul_rev,Rat.one_mul,invone,Rat.mul_one]
  have swap (a b c : Rat) : a*(b*c)=b*(a*c) := by
    rw [←Rat.mul_assoc, Rat.mul_comm a b, Rat.mul_assoc]
  simp only [Rat.mul_comm, swap]
theorem budgetValue_eq {w Z : Nat} (hw : 1<w) (hZ : 1<Z) :
    budgetValue w Z = budget (kLimit Z) (iLimit w Z) (1/(w:Rat)) (1/(Z:Rat)) :=
  explicit_eq hw hZ (kLimit Z) (iLimit w Z)
def correctionValue (Z : Nat) : Mode → Rat
  | .ordinary => 0
  | .parity => 4/(3*(Z:Rat))
  | .sixHoles => (1365/1024:Rat)*(1/(Z:Rat))
theorem correction_eq (Z : Nat) (mode : Mode) : value (correction Z mode) = correctionValue Z mode := by
  cases mode with
  | ordinary => change value ⟨0,1⟩ = 0; decide +kernel
  | parity =>
    change value ⟨4,3*Z⟩ = 4/(3*(Z:Rat))
    rw [value_eq_div,Rat.natCast_mul]
    rfl
  | sixHoles =>
    change value ⟨1365,1024*Z⟩ = (1365/1024:Rat)*(1/(Z:Rat))
    rw [value_eq_div,Rat.natCast_mul]
    simp only [Rat.div_def,Rat.inv_mul_rev,Rat.one_mul]
    change 1365*((Z:Rat)⁻¹*(1024:Rat)⁻¹) = (1365*(1024:Rat)⁻¹)*(Z:Rat)⁻¹
    rw [Rat.mul_assoc, Rat.mul_comm (Z:Rat)⁻¹]
theorem tailCap_eq (w e : Nat) (mode : Mode) (ok : (makeConfig w e mode).valid = true) :
    let Z := 2^e
    value (makeConfig w e mode).tailCap =
      (1-(budget (kLimit Z) (iLimit w Z) (1/(w:Rat)) (1/(Z:Rat)) - correctionValue Z mode))⁻¹ := by
  obtain ⟨hw,hZ,_⟩ := (valid_iff w e mode).mp ok
  exact (corrected_budget w e mode ok).2.trans (by rw [budgetValue_eq hw hZ,correction_eq])
end WitegForest.BudgetGeometric
end

section
namespace WitegForest.BudgetGeometric
open Fraction ConfigBudget
theorem corrected_lt_one (w e : Nat) (mode : Mode) (ok : (makeConfig w e mode).valid = true) :
    let Z := 2^e
    budget (kLimit Z) (iLimit w Z) (1/(w:Rat)) (1/(Z:Rat)) - correctionValue Z mode < 1 := by
  let Z := 2^e
  let t := (raw w Z).sub (correction Z mode)
  let D := budget (kLimit Z) (iLimit w Z) (1/(w:Rat)) (1/(Z:Rat)) - correctionValue Z mode
  change D<1
  have valid := (valid_iff w e mode).mp ok
  have small : t.lt one = true := valid.2.2.2.2
  have order : t.num < t.den := by simpa [Fraction.lt,one] using small
  have num : 0 < (makeConfig w e mode).tailCap.num := by change 0<t.den; omega
  have den := (corrected_budget w e mode ok).1
  have cap_pos : 0 < value (makeConfig w e mode).tailCap := by
    rw [value_eq_div,Rat.div_def]
    exact Rat.mul_pos (Rat.natCast_pos.mpr num) (Rat.inv_pos.mpr (Rat.natCast_pos.mpr den))
  have eq : value (makeConfig w e mode).tailCap = (1-D)⁻¹ := tailCap_eq w e mode ok
  have diff : 0<1-D := Rat.inv_pos.mp (eq ▸ cap_pos)
  have enlarged : 0+D < (1-D)+D := Rat.add_lt_add_right.mpr diff
  simpa only [Rat.zero_add,Rat.sub_add_cancel] using enlarged
end WitegForest.BudgetGeometric
end

section
namespace WitegTerminalEuler
open WitegTagCancellation WitegRefinedPrices
local instance : Std.Associative (α := Rat) (· * ·) := ⟨Rat.mul_assoc⟩
local instance : Std.Commutative (α := Rat) (· * ·) := ⟨Rat.mul_comm⟩
local instance : Std.Associative (α := Rat) (· + ·) := ⟨Rat.add_assoc⟩
local instance : Std.Commutative (α := Rat) (· + ·) := ⟨Rat.add_comm⟩
def cost (p : Nat) : Rat := 2/((p+1:Nat):Rat)
def mass : List Nat → Rat
  | [] => 0
  | p::ps => cost p + mass ps
private theorem cost_pos (p : Nat) : 0<cost p := by
  rw [cost,Rat.div_def]
  exact Rat.mul_pos (by decide) (Rat.inv_pos.mpr (Rat.natCast_pos.mpr (by omega)))
private theorem cap_one {p : Nat} (hp : 1<p) : 1≤cap p := by
  have v : 0<((p-1:Nat):Rat) := Rat.natCast_pos.mpr (by omega)
  apply Rat.le_of_mul_le_mul_right (c:=((p-1:Nat):Rat)) _ v
  rw [Rat.one_mul,cap,Rat.div_mul_cancel (Rat.ne_of_gt v)]
  exact Rat.natCast_le_natCast.mpr (by omega)
private theorem cap_identity {p : Nat} (hp : 1<p) : cap p*(1-cost p)=1 := by
  let x : Rat := ((p+1:Nat):Rat)
  let y : Rat := ((p-1:Nat):Rat)
  have xn : x≠0 := fun h => by have := Rat.natCast_eq_zero_iff.mp h; omega
  have yn : y≠0 := fun h => by have := Rat.natCast_eq_zero_iff.mp h; omega
  have eq : y+2=x := (Rat.natCast_add (p-1) 2).symm.trans (congrArg (fun n : Nat => (n:Rat)) (by omega : p-1+2=p+1))
  have diff : x-2=y := by rw [←eq, Rat.add_sub_cancel]
  have back : (1-2/x)*x=y := by
    rw [Rat.sub_eq_add_neg,Rat.add_mul,Rat.one_mul,Rat.neg_mul,Rat.div_mul_cancel xn]
    simpa only [Rat.sub_eq_add_neg] using diff
  change (x/y)*(1-2/x)=1
  calc (x/y)*(1-2/x) = ((1-2/x)*x)*y⁻¹ := by rw [Rat.div_def x y]; ac_rfl
       _ = 1 := by rw [back,Rat.mul_inv_cancel y yn]
private theorem first_order_step {a b : Rat} (ha : 0≤a) (hb : 0≤b) :
    1-(a+b) ≤ (1-a)*(1-b) := by
  have expand : (1-a)*(1-b) = (1-(a+b))+a*b := by
    simp only [Rat.sub_eq_add_neg,Rat.add_mul,Rat.mul_add,Rat.one_mul,Rat.mul_one,
      Rat.neg_mul,Rat.mul_neg,Rat.neg_neg,Rat.neg_add]
    ac_rfl
  rw [expand]
  have h : (1-(a+b))+0 ≤ (1-(a+b))+a*b := Rat.add_le_add_left.mpr (Rat.mul_nonneg ha hb)
  simpa only [Rat.add_zero] using h
private theorem mass_nonneg (xs : List Nat) : 0≤ mass xs := by
  induction xs with
  | nil => exact Rat.le_refl
  | cons p ps ih => exact Rat.add_nonneg (Rat.le_of_lt (cost_pos p)) ih
private theorem product_nonneg {xs : List Nat} (valid : ∀p∈xs, 1<p) : 0≤product cap xs := by
  induction xs with
  | nil => decide
  | cons p ps ih =>
    exact Rat.mul_nonneg (Rat.le_trans (by decide : (0:Rat)≤1) (cap_one (valid p (by simp))))
      (ih (fun q hq => valid q (List.mem_cons_of_mem _ hq)))
private theorem first_order {xs : List Nat} (valid : ∀p∈xs, 1<p) :
    product cap xs*(1-mass xs) ≤ 1 := by
  induction xs with
  | nil => decide +kernel
  | cons p ps ih =>
    have vh := valid p (by simp)
    have vt (q) (hq : q∈ps) := valid q (List.mem_cons_of_mem _ hq)
    let c := cap p
    let v := product cap ps
    calc product cap (p::ps)*(1-mass (p::ps)) ≤ (c*v)*((1-cost p)*(1-mass ps)) :=
           Rat.mul_le_mul_of_nonneg_left (first_order_step (Rat.le_of_lt (cost_pos p)) (mass_nonneg ps)) (product_nonneg valid)
         _ = (cap p*(1-cost p))*(v*(1-mass ps)) := by dsimp [c]; ac_rfl
         _ ≤ 1 := by rw [cap_identity vh,Rat.one_mul]; exact ih vt
theorem omitted_product {xs : List Nat} {D : Rat} (valid : ∀p∈xs, 1<p)
    (covered : mass xs≤D) (small : D<1) : product cap xs ≤ 1/(1-D) := by
  have diff : 0<1-D := (Rat.lt_iff_sub_pos D 1).mp small
  apply Rat.le_of_mul_le_mul_right (c:=1-D) _ diff
  rw [Rat.div_mul_cancel (Rat.ne_of_gt diff)]
  have order : 1-D ≤ 1-mass xs := by
    simp only [Rat.sub_eq_add_neg]
    exact Rat.add_le_add_left.mpr (Rat.neg_le_neg covered)
  exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left order (product_nonneg valid)) (first_order valid)
private theorem product_one_le {xs : List Nat} (valid : ∀ p∈xs, 1<p) : 1≤product cap xs := by
  induction xs with
  | nil => exact Rat.le_refl
  | cons p ps ih =>
    have vt (q) (hq : q∈ps) := valid q (List.mem_cons_of_mem _ hq)
    have h := Rat.mul_le_mul_of_nonneg_right (cap_one (valid p (by simp))) (product_nonneg vt)
    rw [Rat.one_mul] at h
    exact Rat.le_trans (ih vt) h
private theorem prod_perm {xs ys : List Nat} (h : xs.Perm ys) : product cap xs = product cap ys := by
  induction h with
  | nil => rfl
  | cons p h ih => exact congrArg (fun a => cap p*a) ih
  | swap p q xs => simp only [product]; ac_rfl
  | trans h i hx hy => exact hx.trans hy
private theorem prod_append (xs ys : List Nat) : product cap (xs++ys) = product cap xs*product cap ys := by
  induction xs with
  | nil => exact (Rat.one_mul _).symm
  | cons p ps ih => simp only [List.cons_append,product,ih,Rat.mul_assoc]
theorem known_product {actual catalog : List Nat} (distinct : actual.Nodup)
    (covered : ∀p∈actual, p∈catalog) (valid : ∀p∈catalog, 1<p) :
    product cap actual ≤ product cap catalog := by
  induction actual generalizing catalog with
  | nil => exact product_one_le valid
  | cons p ps ih =>
    obtain ⟨fresh,nd⟩ := List.nodup_cons.mp distinct
    have pm : p∈catalog := covered p (by simp)
    have tail_cov (q) (hq : q∈ps) : q∈catalog.erase p := by
      have ne : q≠p := fun e => fresh (e ▸ hq)
      exact (List.mem_erase_of_ne ne).mpr (covered q (List.mem_cons_of_mem _ hq))
    have ve (q) (hq : q∈catalog.erase p) := valid q (List.mem_of_mem_erase hq)
    rw [prod_perm (List.perm_cons_erase pm)]
    exact Rat.mul_le_mul_of_nonneg_left (ih nd tail_cov ve)
      (Rat.le_trans (by decide : (0:Rat)≤1) (cap_one (valid p pm)))
theorem terminal_bound (actual catalog : List Nat) (distinct : actual.Nodup)
    (va : ∀p∈actual, 1<p) (vc : ∀p∈catalog, 1<p) {D : Rat}
    (hidden_mass : mass (actual.filter (fun p => !catalog.contains p))≤D) (small : D<1) :
    product cap actual ≤ product cap catalog*(1/(1-D)) := by
  let known := actual.filter (fun p => catalog.contains p)
  let hidden := actual.filter (fun p => !catalog.contains p)
  have nd : known.Nodup := distinct.sublist List.filter_sublist
  have cov (p) (hp : p∈known) : p∈catalog := List.contains_iff_mem.mp (List.mem_filter.mp hp).2
  have vh (p) (hp : p∈hidden) := va p (List.mem_filter.mp hp).1
  have hk := known_product nd cov vc
  have ho := omitted_product vh hidden_mass small
  have all : product cap actual = product cap known*product cap hidden :=
    (prod_perm (List.filter_append_perm (fun p => catalog.contains p) actual)).symm.trans (prod_append known hidden)
  rw [all]
  exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right hk (product_nonneg vh))
    (Rat.mul_le_mul_of_nonneg_left ho (product_nonneg vc))
private theorem endpoints_eq (stripped : Nat → Nat) (pending : List Nat) (valid : ∀p∈pending, 2≤p) :
    product (fun p => if stripped p=1 then cap (max 2 p) else 1) pending =
    product cap (pending.filter (fun p => decide (stripped p=1))) := by
  induction pending with
  | nil => rfl
  | cons p ps ih =>
    have vt (q) (hq : q∈ps) := valid q (List.mem_cons_of_mem _ hq)
    by_cases h : stripped p=1
    · simp [product,h,Nat.max_eq_right (valid p (by simp)),ih vt]
    · simp [product,h,ih vt]
theorem endpoint_bound (stripped : Nat → Nat) (pending possible : List Nat)
    (w e : Nat) (mode : WitegForest.Mode) (ok : (WitegForest.makeConfig w e mode).valid=true)
    (distinct : pending.Nodup) (valid : ∀ p∈pending, 2≤p) (vc : ∀ p∈possible, 1<p)
    (hidden : mass ((pending.filter (fun p => decide (stripped p=1))).filter (fun p => !possible.contains p)) ≤
      WitegForest.BudgetGeometric.budget (WitegForest.ConfigBudget.kLimit (2^e))
        (WitegForest.ConfigBudget.iLimit w (2^e)) (1/(w:Rat)) (1/((2^e:Nat):Rat)) -
        WitegForest.BudgetGeometric.correctionValue (2^e) mode) :
    product (fun p => if stripped p=1 then cap (max 2 p) else 1) pending ≤
      product cap possible * WitegForest.Fraction.value (WitegForest.makeConfig w e mode).tailCap := by
  rw [endpoints_eq stripped pending valid,WitegForest.BudgetGeometric.tailCap_eq w e mode ok]
  have hv (p) (hp : p∈pending.filter (fun p => decide (stripped p=1))) : 1<p :=
    valid p (List.mem_filter.mp hp).1
  have bound := terminal_bound _ possible (distinct.sublist List.filter_sublist) hv vc hidden
    (WitegForest.BudgetGeometric.corrected_lt_one w e mode ok)
  simpa only [Rat.div_def, Rat.one_mul] using bound
end WitegTerminalEuler
end

section
namespace WitegHiddenGeometric
open WitegForest.BudgetGeometric
local instance : Std.Associative (α := Rat) (· * ·) := ⟨Rat.mul_assoc⟩
local instance : Std.Commutative (α := Rat) (· * ·) := ⟨Rat.mul_comm⟩
local instance : Std.Associative (α := Rat) (· + ·) := ⟨Rat.add_assoc⟩
local instance : Std.Commutative (α := Rat) (· + ·) := ⟨Rat.add_comm⟩
theorem add_mono {a b c d : Rat} (h : a≤b) (g : c≤d) : a+c≤b+d :=
  Rat.le_trans (Rat.add_le_add_right.mpr h) (Rat.add_le_add_left.mpr g)
theorem mul_mono {a b c d : Rat} (h : a≤b) (g : c≤d) (hc : 0≤c) (hb : 0≤b) :
    a*c≤b*d := Rat.le_trans (Rat.mul_le_mul_of_nonneg_right h hc) (Rat.mul_le_mul_of_nonneg_left g hb)
theorem pow_add (r : Rat) (a b : Nat) : r^(a+b) = r^a*r^b := by
  induction b with
  | zero => rw [Nat.add_zero,Rat.pow_zero,Rat.mul_one]
  | succ b ih => rw [Nat.add_succ,Rat.pow_succ,ih,Rat.pow_succ,Rat.mul_assoc]
theorem geom_shift (r : Rat) (a b : Nat) : geom r (a+b) = geom r a+r^a*geom r b := by
  induction b with
  | zero => simp only [Nat.add_zero,geom,Rat.mul_zero,Rat.add_zero]
  | succ b ih =>
    rw [Nat.add_succ,geom,ih,pow_add,geom,Rat.mul_add,Rat.add_assoc]
theorem geom_pos {r : Rat} (h : 0≤r) (n : Nat) : 0≤geom r n := by
  induction n with
  | zero => exact Rat.le_refl
  | succ n ih => exact Rat.add_nonneg ih (Rat.pow_nonneg h)
theorem geom_le {r : Rat} (h : 0≤r) (hu : r<1) (n : Nat) : geom r n ≤ 1/(1-r) := by
  let t := 1/(1-r)
  have pd : 0<1-r := (Rat.lt_iff_sub_pos ..).mp hu
  have tp : 0≤t := by simpa only [t,Rat.div_def,Rat.one_mul] using Rat.le_of_lt (Rat.inv_pos.mpr pd)
  have fixed : 1+r*t=t := by
    have eq : (1-r)*t=1 := by change (1-r)*(1/(1-r))=1; rw [Rat.mul_comm,Rat.div_mul_cancel (Rat.ne_of_gt pd)]
    calc
      _ = (1-r)*t+r*t := congrArg (fun x => x+r*t) eq.symm
      _ = ((1-r)+r)*t := (Rat.add_mul ..).symm
      _ = t := by rw [Rat.sub_add_cancel,Rat.one_mul]
  induction n with
  | zero => exact tp
  | succ n ih =>
    have step : geom r (n+1) = 1+r*geom r n := by
      rw [Nat.add_comm,geom_shift]; simp only [geom,Rat.pow_zero,Rat.zero_add,Rat.pow_one]
    rw [step]
    change 1+r*geom r n ≤ t
    rw [←fixed]
    exact Rat.add_le_add_left.mpr (Rat.mul_le_mul_of_nonneg_left ih h)
theorem shifted_le {r : Rat} (h : 0≤r) (hu : r<1) (s n : Nat) :
    r^s*geom r n ≤ 1/(1-r) - geom r s := by
  apply Rat.le_sub_iff.mpr
  rw [Rat.add_comm,←geom_shift]
  exact geom_le h hu _
theorem three_strips {r s : Rat} (r0 : 0≤r) (r1 : r<1) (s0 : 0≤ s) (s1 : s<1)
    (I K a b c d e f : Nat) :
    geom (1/2) a * geom r b * (s * geom s c) +
      geom (1/2) d * (r^(I+1) * geom r e) +
      (((1/2 : Rat)^K) * geom (1/2) f) * geom r (I+1) ≤ budget K I r s := by
  have half (n : Nat) : geom (1/2) n ≤ 2 := by
    have eq : 1/(1-1/2 : Rat)=2 := by decide +kernel
    have bound := geom_le (r:=(1/2:Rat)) (by decide +kernel) (by decide +kernel) n
    rwa [eq] at bound
  have two : (0:Rat)≤2 := by decide
  have rinv : 0 ≤ 1/(1-r) := Rat.le_trans (geom_pos r0 b) (geom_le r0 r1 b)
  have sterm := Rat.mul_le_mul_of_nonneg_left (geom_le s0 s1 c) s0
  have first := mul_mono (mul_mono (half a) (geom_le r0 r1 b) (geom_pos r0 b) two) sterm
    (Rat.mul_nonneg s0 (geom_pos s0 c)) (Rat.mul_nonneg two rinv)
  have second := mul_mono (half d) (shifted_le r0 r1 (I+1) e)
    (Rat.mul_nonneg (Rat.pow_nonneg r0) (geom_pos r0 e)) two
  have third := Rat.mul_le_mul_of_nonneg_right
    (Rat.mul_le_mul_of_nonneg_left (half f) (Rat.pow_nonneg (n:=K) (by decide +kernel : (0:Rat)≤1/2)))
    (geom_pos r0 (I+1))
  rw [Rat.mul_comm ((1/2:Rat)^K) 2] at third
  have combined := add_mono (add_mono first second) third
  simpa only [budget,Rat.div_def,Rat.one_mul] using combined
end WitegHiddenGeometric
end

section
namespace WitegHiddenBoxes
open WitegHiddenGeometric WitegForest.BudgetGeometric
local instance : Std.Associative (α := Rat) (· * ·) := ⟨Rat.mul_assoc⟩
local instance : Std.Commutative (α := Rat) (· * ·) := ⟨Rat.mul_comm⟩
local instance : Std.Associative (α := Rat) (· + ·) := ⟨Rat.add_assoc⟩
local instance : Std.Commutative (α := Rat) (· + ·) := ⟨Rat.add_comm⟩
abbrev Index := Nat × Nat × Nat
def weight (r s : Rat) (x : Index) := (1/2:Rat)^x.1 * r^x.2.1 * s^x.2.2
def val (w z : Nat) (x : Index) := 2^(x.1+1) * (w^x.2.1 * z^x.2.2)
def omitted (K I : Nat) (x : Index) : Prop := 0<x.2.2 ∨ I<x.2.1 ∨ K≤x.1
def sumBy {α : Type} (f : α → Rat) : List α → Rat
  | [] => 0
  | x::xs => f x+sumBy f xs
theorem sum_append {α : Type} (f : α → Rat) (xs ys : List α) :
    sumBy f (xs++ys)=sumBy f xs+sumBy f ys := by
  induction xs with
  | nil => exact (Rat.zero_add _).symm
  | cons x xs ih => simp only [List.cons_append,sumBy,ih,Rat.add_assoc]
theorem sum_map {α β : Type} (f : β → Rat) (g : α → β) (xs : List α) :
    sumBy f (xs.map g)=sumBy (fun x => f (g x)) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons,sumBy,ih]
theorem sum_flat {α β : Type} (f : β → Rat) (g : α → List β) (xs : List α) :
    sumBy f (xs.flatMap g)=sumBy (fun x => sumBy f (g x)) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.flatMap_cons,sum_append,ih,sumBy]
theorem sum_scale {α : Type} (f : α → Rat) (xs : List α) (c : Rat) :
    sumBy (fun x => c*f x) xs = c*sumBy f xs := by
  induction xs with
  | nil => exact (Rat.mul_zero _).symm
  | cons x xs ih => simp only [sumBy,ih,Rat.mul_add]
theorem range_geom (r : Rat) (n : Nat) : sumBy (fun j => r^j) (List.range n)=geom r n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.range_succ,sum_append,ih]; simp only [sumBy,Rat.add_zero,geom]
def box (o : Index) (a b c : Nat) : List Index :=
  (List.range a).flatMap fun k => (List.range b).flatMap fun i =>
    (List.range c).map fun j => (o.1+k,o.2.1+i,o.2.2+j)
theorem mem_box {o x : Index} {a b c : Nat}
    (hk : o.1 ≤ x.1 ∧ x.1 < o.1+a) (hi : o.2.1 ≤ x.2.1 ∧ x.2.1 < o.2.1+b)
    (hj : o.2.2 ≤ x.2.2 ∧ x.2.2 < o.2.2+c) : x ∈ box o a b c := by
  apply List.mem_flatMap.mpr
  refine ⟨x.1-o.1,List.mem_range.mpr (by omega),List.mem_flatMap.mpr ?_⟩
  refine ⟨x.2.1-o.2.1,List.mem_range.mpr (by omega),List.mem_map.mpr ?_⟩
  exact ⟨x.2.2-o.2.2,List.mem_range.mpr (by omega),Prod.ext (by dsimp; omega) (Prod.ext (by dsimp; omega) (by dsimp; omega))⟩
theorem weight_box (r s : Rat) (o : Index) (a b c : Nat) :
    sumBy (weight r s) (box o a b c)=weight r s o * geom (1/2) a * geom r b * geom s c := by
  have term (k i j : Nat) : weight r s (o.1+k,o.2.1+i,o.2.2+j) =
      (weight r s o*(1/2:Rat)^k*r^i)*s^j := by
    simp only [weight,pow_add]; ac_rfl
  have layer (k : Nat) : sumBy (fun i => weight r s o * (1/2:Rat)^k * r^i * geom s c)
      (List.range b) = (weight r s o * geom s c * (1/2:Rat)^k) * geom r b := by
    have re (i : Nat) : weight r s o * (1/2:Rat)^k * r^i * geom s c =
        (weight r s o * geom s c * (1/2:Rat)^k)*r^i := by ac_rfl
    simp only [re,sum_scale,range_geom]
  have re (k : Nat) : weight r s o*geom s c*(1/2:Rat)^k*geom r b =
      (weight r s o*geom s c*geom r b)*(1/2:Rat)^k := by ac_rfl
  simp only [box,sum_flat,sum_map,term,sum_scale,range_geom,layer,re]
  ac_rfl
def boxes (K I n : Nat) := box (0,0,1) n n n ++ box (0,I+1,0) n n 1 ++ box (K,0,0) n (I+1) 1
theorem covers {x : Index} {K I n : Nat} (limit : x.1<n ∧ x.2.1<n ∧ x.2.2<n)
    (out : omitted K I x) : x∈boxes K I n := by
  by_cases j : 0<x.2.2
  · apply List.mem_append_left
    apply List.mem_append_left
    apply mem_box <;> dsimp <;> omega
  by_cases i : I<x.2.1
  · apply List.mem_append_left
    apply List.mem_append_right
    apply mem_box <;> dsimp <;> omega
  have k : K ≤ x.1 := by rcases out with h|h|h <;> omega
  apply List.mem_append_right
  apply mem_box <;> dsimp <;> omega
theorem boxes_le {r s : Rat} (r0 : 0≤r) (r1 : r<1) (s0 : 0≤ s) (s1 : s<1) (K I n : Nat) :
    sumBy (weight r s) (boxes K I n) ≤ budget K I r s := by
  rw [boxes,sum_append,sum_append,weight_box,weight_box,weight_box]
  simp only [weight,Rat.pow_zero,Rat.pow_one,Rat.one_mul,Rat.mul_one,
    show geom s 1=1 by simp only [geom,Rat.pow_zero,Rat.zero_add]]
  have left (x y t u : Rat) : x*y*t*u = y*t*(x*u) := by ac_rfl
  have mid (x y t : Rat) : x*y*t = y*(x*t) := by ac_rfl
  rw [left s,mid (r^(I+1))]
  exact three_strips r0 r1 s0 s1 I K n n n n n n
end WitegHiddenBoxes
end

section
namespace WitegHiddenSum
open WitegHiddenGeometric WitegHiddenBoxes WitegForest.BudgetGeometric
local instance : Std.Associative (α := Rat) (· * ·) := ⟨Rat.mul_assoc⟩
local instance : Std.Commutative (α := Rat) (· * ·) := ⟨Rat.mul_comm⟩
local instance : Std.Associative (α := Rat) (· + ·) := ⟨Rat.add_assoc⟩
local instance : Std.Commutative (α := Rat) (· + ·) := ⟨Rat.add_comm⟩
theorem weight_pos {r s : Rat} (r0 : 0≤r) (s0 : 0≤ s) (x : Index) : 0≤weight r s x :=
  Rat.mul_nonneg (Rat.mul_nonneg (Rat.pow_nonneg (by decide +kernel : (0:Rat)≤1/2)) (Rat.pow_nonneg r0))
    (Rat.pow_nonneg s0)
private theorem mass_erase {α : Type} [DecidableEq α] (f : α → Rat) (x : α) (xs : List α) (mem : x∈xs) :
    sumBy f xs=f x+sumBy f (xs.erase x) := by
  induction xs with
  | nil => cases mem
  | cons y ys ih =>
    by_cases h : y=x
    · subst y; rw [List.erase_cons_head]; rfl
    · have ne : x ≠ y := Ne.symm h
      rw [List.erase_cons_tail (by simpa only [beq_iff_eq] using h)]
      simp only [sumBy,ih ((List.mem_cons.mp mem).resolve_left ne)]
      ac_rfl
private theorem sum_le {α : Type} [DecidableEq α] (f : α → Rat) (nonneg : ∀ x,0 ≤ f x)
    {xs : List α} (nd : xs.Nodup) (ys : List α) (cov : ∀ x ∈ xs, x ∈ ys) : sumBy f xs ≤ sumBy f ys := by
  induction xs generalizing ys with
  | nil =>
    change 0≤ sumBy f ys
    induction ys with
    | nil => exact Rat.le_refl
    | cons x u h =>
      apply Rat.add_nonneg (nonneg x)
      exact h (by simp)
  | cons x xs ih =>
    have fresh := List.nodup_cons.mp nd
    have xm := cov x (by simp)
    rw [mass_erase f x ys xm]
    apply Rat.add_le_add_left.mpr
    apply ih fresh.2
    intro q hq
    have ne : q≠x := by intro eq; exact fresh.1 (eq ▸ hq)
    exact (List.mem_erase_of_ne ne).mpr (cov q (List.mem_cons_of_mem _ hq))
private theorem finite_bound (xs : List Index) : ∃ n,∀ x∈xs, x.1<n ∧ x.2.1<n ∧ x.2.2<n := by
  induction xs with
  | nil => exact ⟨0,by simp⟩
  | cons x xs ih =>
    obtain ⟨n,bound⟩ := ih
    refine ⟨max n (max x.1 (max x.2.1 x.2.2))+1,?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl|ht
    · omega
    · have := bound y ht; omega
private theorem inv_pow' (a : Rat) (n : Nat) : a⁻¹^n=(a^n)⁻¹ := by
  induction n with
  | zero => simp only [Rat.pow_zero]; decide +kernel
  | succ n ih => rw [Rat.pow_succ,Rat.pow_succ,ih,Rat.inv_mul_rev,Rat.mul_comm]
theorem cost_eq {w z p : Nat} {x : Index} (eq : p+1=val w z x) :
    WitegTerminalEuler.cost p = weight (1/(w:Rat)) (1/(z:Rat)) x := by
  simp only [WitegTerminalEuler.cost,eq,val,weight,Rat.natCast_mul,Rat.natCast_pow,
    Rat.natCast_ofNat,Rat.div_def,Rat.one_mul,inv_pow',Rat.pow_succ,Rat.inv_mul_rev]
  have cancel : (2:Rat)*2⁻¹=1 := by decide +kernel
  calc
    _ = ((2:Rat)*2⁻¹)*(((2:Rat)^x.1)⁻¹*((w:Rat)^x.2.1)⁻¹*((z:Rat)^x.2.2)⁻¹) := by ac_rfl
    _ = _ := by rw [cancel,Rat.one_mul]
theorem reciprocal {Z z : Nat} (lo : 1<Z) (order : Z≤z) :
    0 ≤ (1/(z:Rat)) ∧ 1/(z:Rat) ≤ 1/(Z:Rat) ∧ 1/(Z:Rat) < 1 := by
  have hz : (0:Rat)<z := Rat.natCast_pos.mpr (by omega)
  have hZ : (0:Rat)<Z := Rat.natCast_pos.mpr (by omega)
  refine ⟨by simpa only [Rat.div_def,Rat.one_mul] using Rat.le_of_lt (Rat.inv_pos.mpr hz),?_,?_⟩
  · apply Rat.le_of_mul_le_mul_right (c:=(z:Rat)*Z) _ (Rat.mul_pos hz hZ)
    have zh : (1/(z:Rat))*((z:Rat)*Z)=Z := by rw [←Rat.mul_assoc,Rat.div_mul_cancel (Rat.ne_of_gt hz),Rat.one_mul]
    have Zh : (1/(Z:Rat))*((z:Rat)*Z)=z := by
      rw [Rat.mul_comm (z:Rat) Z,←Rat.mul_assoc,Rat.div_mul_cancel (Rat.ne_of_gt hZ),Rat.one_mul]
    rw [zh,Zh]; exact Rat.natCast_le_natCast.mpr order
  · apply (Rat.mul_lt_mul_right hZ).mp
    rw [Rat.div_mul_cancel (Rat.ne_of_gt hZ),Rat.one_mul]
    exact Rat.natCast_lt_natCast.mpr lo
theorem weight_mono {r s t : Rat} (r0 : 0≤r) (s0 : 0≤ s) (st : s≤t) (x : Index) :
    weight r s x ≤ weight r t x := by
  have pow (n : Nat) : s^n ≤ t^n := by
    induction n with
    | zero => simp only [Rat.pow_zero]; exact Rat.le_refl
    | succ n ih =>
      rw [Rat.pow_succ,Rat.pow_succ]
      exact mul_mono ih st s0 (Rat.pow_nonneg (Rat.le_trans s0 st))
  exact Rat.mul_le_mul_of_nonneg_left (pow x.2.2)
    (Rat.mul_nonneg (Rat.pow_nonneg (by decide +kernel : (0:Rat)≤1/2)) (Rat.pow_nonneg r0))
private theorem assignment {w z Z K I : Nat} {donors : List Nat} (nd : donors.Nodup)
    (choose : ∀p∈donors,∃x, p+1=val w z x ∧ omitted K I x)
    (r0 : 0≤1/(w:Rat)) (z0 : 0≤1/(z:Rat)) (order : 1/(z:Rat)≤1/(Z:Rat)) :
    ∃ xs : List Index, xs.Nodup ∧ xs.map (val w z)=donors.map Nat.succ ∧
      (∀x∈xs,omitted K I x) ∧ WitegTerminalEuler.mass donors ≤ sumBy (weight (1/(w:Rat)) (1/(Z:Rat))) xs := by
  induction donors with
  | nil => exact ⟨[],by simp,rfl,by simp,Rat.le_refl⟩
  | cons p ps ih =>
    obtain ⟨fresh,distinct⟩ := List.nodup_cons.mp nd
    obtain ⟨x,eq,om⟩ := choose p (by simp)
    obtain ⟨xs,distinctXs,ident,coverage,bound⟩ := ih distinct
      (fun q h => choose q (List.mem_cons_of_mem _ h))
    have unseen : x∉xs := by
      intro h
      have got : val w z x∈xs.map (val w z) := List.mem_map.mpr ⟨x,h,rfl⟩
      rw [ident,←eq] at got
      obtain ⟨q,hq,same⟩ := List.mem_map.mp got
      exact fresh (Nat.succ.inj same ▸ hq)
    refine ⟨x::xs,List.nodup_cons.mpr ⟨unseen,distinctXs⟩,?_,?_,?_⟩
    · simp only [List.map_cons,ident,←eq,Nat.succ_eq_add_one]
    · intro y hy
      rcases List.mem_cons.mp hy with rfl|h
      · exact om
      · exact coverage y h
    · apply add_mono _ bound
      rw [cost_eq eq]
      exact weight_mono r0 z0 order x
theorem hidden_mass {w z Z K I : Nat} {donors : List Nat} (hw : 1<w) (hZ : 1<Z) (order : Z≤z)
    (nd : donors.Nodup) (choose : ∀p∈donors,∃x, p+1=val w z x ∧ omitted K I x) :
    WitegTerminalEuler.mass donors ≤ budget K I (1/(w:Rat)) (1/(Z:Rat)) := by
  obtain ⟨r0,_,r1⟩ := reciprocal hw (Nat.le_refl w)
  obtain ⟨z0,st,s1⟩ := reciprocal hZ order
  have s0 := Rat.le_trans z0 st
  obtain ⟨xs,distinct,_,out,bound⟩ := assignment nd choose r0 z0 st
  obtain ⟨n,extent⟩ := finite_bound xs
  exact Rat.le_trans bound (Rat.le_trans (sum_le _ (weight_pos r0 s0) distinct (boxes K I n)
    (fun x h => covers (extent x h) (out x h))) (boxes_le r0 r1 s0 s1 K I n))
theorem hidden_mass_with_holes {w z Z K I : Nat} {donors : List Nat} (hw : 1<w) (hZ : 1<Z)
    (order : Z≤z) (nd : donors.Nodup) (choose : ∀p∈donors,∃x, p+1=val w z x ∧ omitted K I x)
    (holes : List Index) (fresh : holes.Nodup) (outside : ∀x∈holes,omitted K I x)
    (absent : ∀x∈holes,val w z x∉donors.map Nat.succ) :
    WitegTerminalEuler.mass donors + sumBy (weight (1/(w:Rat)) (1/(Z:Rat))) holes ≤
      budget K I (1/(w:Rat)) (1/(Z:Rat)) := by
  obtain ⟨r0,_,r1⟩ := reciprocal hw (Nat.le_refl w)
  obtain ⟨z0,st,s1⟩ := reciprocal hZ order
  have s0 := Rat.le_trans z0 st
  obtain ⟨xs,distinct,ident,out,bound⟩ := assignment nd choose r0 z0 st
  have disj (x : Index) (hx : x∈xs) (y : Index) (hy : y∈holes) : x≠y := by
    rintro rfl
    apply absent x hy
    rw [←ident]
    exact List.mem_map.mpr ⟨x,hx,rfl⟩
  have all := List.nodup_append.mpr ⟨distinct,fresh,disj⟩
  obtain ⟨n,extent⟩ := finite_bound (xs++holes)
  have cover (x : Index) (h : x ∈ xs++holes) : x∈boxes K I n := by
    apply covers (extent x h)
    exact (List.mem_append.mp h).elim (out x) (outside x)
  have upper := sum_le _ (weight_pos r0 s0) all (boxes K I n) cover
  rw [sum_append] at upper
  exact Rat.le_trans (Rat.add_le_add_right.mpr bound) (Rat.le_trans upper (boxes_le r0 r1 s0 s1 K I n))
end WitegHiddenSum
end

section
namespace WitegOrdinaryTerminals
open WitegForest ConfigBudget WitegGenuineDispatch
open WitegTagCancellation WitegRefinedPrices
theorem bounded_mem {w e k i p : Nat} (mode : Mode) (hk : 0<k) (hK : k≤kLimit (2^e))
    (hI : i≤ iLimit w (2^e)) (form : p+1=2^k*w^i)
    (permitted : WitegDonorFilter.permitted w p=true) : p∈(makeConfig w e mode).terminals := by
  change p∈(List.range (kLimit (2^e))).flatMap (fun t => (powers w (2^e)).filterMap fun wi =>
    let n := 2^(t+1)*wi-1
    if WitegDonorFilter.permitted w n then some n else none)
  apply List.mem_flatMap.mpr
  refine ⟨k-1,List.mem_range.mpr (by omega),?_⟩
  apply List.mem_filterMap.mpr
  refine ⟨w^i,List.mem_map.mpr ⟨i,List.mem_range.mpr (by omega),rfl⟩,?_⟩
  simp only [show k-1+1=k by omega,←form,Nat.add_sub_cancel,permitted,↓reduceIte]
def possible (w e L : Nat) := (makeConfig w e .ordinary).terminals.filter (fun p => decide (L≤p))
def hidden (w e L : Nat) (stripped : Nat → Nat) (ps : List Nat) :=
  (ps.filter (fun p => decide (stripped p=1))).filter (fun p => !(possible w e L).contains p)
theorem mass {w e z m d : Nat} {s : State} {ps : List Nat} {stripped : Nat→Nat}
    (ok : (makeConfig w e .ordinary).valid=true) (hz : 2^e≤z) (strict : d< m)
    (live : Live (makeConfig w e .ordinary) z m d stripped s ps) :
    WitegTerminalEuler.mass (hidden w e (lowerAt s) stripped ps) ≤
    BudgetGeometric.budget (kLimit (2^e)) (iLimit w (2^e)) (1/(w:Rat)) (1/((2^e:Nat):Rat)) := by
  let c := makeConfig w e .ordinary
  have guards := (valid_iff w e .ordinary).mp ok
  have nd : ps.Nodup := live.pool.sublist (List.sublist_append_right s.tags ps)
  apply WitegHiddenSum.hidden_mass guards.1 guards.2.1 hz ((nd.sublist List.filter_sublist).sublist List.filter_sublist)
  intro p h
  obtain ⟨hm,miss⟩ := List.mem_filter.mp h
  obtain ⟨hp,strip⟩ := List.mem_filter.mp hm
  have zero : stripped p=1 := of_decide_eq_true strip
  have notListed : p∉possible w e (lowerAt s) := by simpa using miss
  have cutoff : lowerAt s ≤ p := WitegBalanceJump.covers live.balance strict (by decide)
    (fun q hq => (live.ground q hq).1) p hp
  have off : p∉c.terminals := fun member => notListed (List.mem_filter.mpr ⟨member,decide_eq_true cutoff⟩)
  obtain ⟨_,perm,k,i,j,hk,_,representation⟩ := live.ground p hp
  change p+1=2^k*(w^i*(z^j*stripped p)) at representation
  have form : p+1=2^k*(w^i*z^j) := by simpa only [zero,Nat.mul_one] using representation
  refine ⟨(k-1,i,j),?_,?_⟩
  · change p+1=2^(k-1+1)*(w^i*z^j)
    simpa only [show k-1+1=k by omega] using form
  · change 0<j ∨ iLimit w (2^e)< i ∨ kLimit (2^e)≤k-1
    by_cases hj : j=0
    · by_cases hi : i≤ iLimit w (2^e)
      · by_cases hK : k≤kLimit (2^e)
        · exact False.elim (off (bounded_mem .ordinary hk hK hi
            (by simpa only [hj,Nat.pow_zero,Nat.mul_one] using form) perm))
        · omega
      · omega
    · omega
private theorem catalog_product (xs : List Nat) :
    Fraction.ratProduct (xs.map ceiling) = product cap xs := by
  induction xs with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.map_cons,Fraction.ratProduct,product,ih,Fraction.value_eq_div,ceiling,cap]
theorem endpoints {w e z m d : Nat} {s : State} {ps : List Nat} {stripped : Nat→Nat}
    (ok : (makeConfig w e .ordinary).valid=true) (hz : 2^e≤z) (strict : d< m)
    (live : Live (makeConfig w e .ordinary) z m d stripped s ps) :
    product (fun p => if stripped p=1 then cap (max 2 p) else 1) ps ≤
      Fraction.value (terminalCap (makeConfig w e .ordinary) (lowerAt s)) := by
  let c := makeConfig w e .ordinary
  have L2 : 2≤lowerAt s := Nat.le_trans (by have := live.large; omega) (Nat.le_max_left ..)
  have vc (p) (h : p∈possible w e (lowerAt s)) : 1<p :=
    Nat.le_trans L2 (of_decide_eq_true (List.mem_filter.mp h).2)
  have nd : ps.Nodup := live.pool.sublist (List.sublist_append_right s.tags ps)
  have mh := mass ok hz strict live
  have main := WitegTerminalEuler.endpoint_bound stripped ps (possible w e (lowerAt s)) w e .ordinary ok nd
    (fun p hp => live.sizes p (List.mem_append_right _ hp)) vc (by
      simpa only [hidden,BudgetGeometric.correctionValue,Rat.sub_eq_add_neg,Rat.neg_zero,Rat.add_zero] using mh)
  have pos := corrected_budget w e .ordinary ok
  change _ ≤ Fraction.value (terminalCap c (lowerAt s))
  rw [(terminalCap_value c L2 pos.1).2,catalog_product,Rat.mul_comm]
  exact main
end WitegOrdinaryTerminals
end

section
namespace WitegCapacityIndex
abbrev Pair := Nat × Nat
def leastTag (d : Nat) (tags : List Nat) : Nat :=
  ((tags.filter (fun q => d % q == 0)).min?).getD 0
def charge (tags : List Nat) (v : Pair) : Option Pair :=
  if 1 < v.2 then some (v.1, leastTag v.2 tags) else none
def pays (tags : List Nat) (q d : Nat) : Bool :=
  decide (1 < d) && tags.contains q && decide (q ∣ d) &&
    tags.all (fun t => decide (t ∣ d → q ≤ t))
theorem pays_iff_least {q d : Nat} {tags : List Nat} (pos : 0 < q) :
    pays tags q d = true ↔ 1 < d ∧ q = leastTag d tags := by
  let ds := tags.filter (fun t => d % t == 0)
  have mem (t : Nat) : t ∈ ds ↔ t ∈ tags ∧ t ∣ d := by
    simp [ds, Nat.dvd_iff_mod_eq_zero]
  have iff : ds.min? = some q ↔ q ∈ tags ∧ q ∣ d ∧ ∀ t ∈ tags, t ∣ d → q ≤ t := by
    rw [List.min?_eq_some_iff, mem]
    constructor
    · rintro ⟨⟨hq,hd⟩,le⟩
      exact ⟨hq,hd,fun t ht div => le t ((mem _).mpr ⟨ht,div⟩)⟩
    · rintro ⟨hq,hd,le⟩
      exact ⟨⟨hq,hd⟩,fun t ht => le _ ((mem _).mp ht).1 ((mem _).mp ht).2⟩
  have op : ds.min? = some q ↔ q = ds.min?.getD 0 := by
    cases ds.min? with
    | none => simp [Nat.ne_of_gt pos]
    | some n => simp [eq_comm]
  change pays tags q d = true ↔ 1 < d ∧ q = ds.min?.getD 0
  rw [← op, iff]
  simp [pays, and_assoc, Decidable.imp_iff_not_or]
def fastFloor (tags : List Nat) (q a : Nat) (xs : List Pair) : Nat :=
  (xs.filterMap (charge tags)).foldl (fun acc (p,r) => if q == r then min acc p else acc) a
def referenceFloor (tags : List Nat) (q a : Nat) (xs : List Pair) : Nat :=
  ((xs.filter (fun v => pays tags q v.2)).map Prod.fst).foldr Nat.min a
private theorem le_fast (tags : List Nat) (q b : Nat) (xs : List Pair) (a : Nat) :
    b ≤ fastFloor tags q a xs ↔ b ≤ a ∧
      ∀ v ∈ xs, 1 < v.2 → q = leastTag v.2 tags → b ≤ v.1 := by
  induction xs generalizing a with
  | nil => simp [fastFloor]
  | cons v xs ih =>
    rcases v with ⟨p,d⟩
    by_cases hd : 1 < d
    · by_cases same : q = leastTag d tags
      · simp only [fastFloor, List.filterMap_cons, charge, hd, if_true,
          List.foldl_cons, same, beq_self_eq_true] at ⊢
        change (b ≤ fastFloor tags (leastTag d tags) (min a p) xs) ↔ _
        have eq := ih (min a p)
        rw [same] at eq
        rw [eq]
        simp [List.mem_cons, hd, and_assoc]
      · simp only [fastFloor, List.filterMap_cons, charge, hd, if_true, List.foldl_cons,
          beq_eq_false_iff_ne.mpr same]
        change b ≤ fastFloor tags q a xs ↔ _
        rw [ih]
        simp [same, List.mem_cons]
    · simp only [fastFloor, List.filterMap_cons, charge, hd, if_false]
      change b ≤ fastFloor tags q a xs ↔ _
      rw [ih]
      simp [hd, List.mem_cons]
private theorem le_reference (tags : List Nat) (q b : Nat) (xs : List Pair) (a : Nat) :
    b ≤ referenceFloor tags q a xs ↔ b ≤ a ∧
      ∀ v ∈ xs, pays tags q v.2 = true → b ≤ v.1 := by
  induction xs with
  | nil => simp [referenceFloor]
  | cons v xs ih =>
    by_cases h : pays tags q v.2 = true
    · simp only [referenceFloor, List.filter_cons, h, if_true, List.map_cons, List.foldr_cons]
      change b ≤ min v.1 (referenceFloor tags q a xs) ↔ _
      rw [Nat.le_min, ih]
      simp [List.mem_cons, h, and_left_comm]
    · simp only [referenceFloor, List.filter_cons, h]
      change b ≤ referenceFloor tags q a xs ↔ _
      rw [ih]
      simp [List.mem_cons, h]
theorem fast_eq_reference {tags : List Nat} {q a : Nat} {xs : List Pair} (pos : 0 < q) :
    fastFloor tags q a xs = referenceFloor tags q a xs := by
  have bounds (b : Nat) : b ≤ fastFloor tags q a xs ↔ b ≤ referenceFloor tags q a xs := by
    rw [le_fast,le_reference]
    simp only [pays_iff_least pos, and_imp]
  exact Nat.le_antisymm ((bounds _).mp (Nat.le_refl _)) ((bounds _).mpr (Nat.le_refl _))
end WitegCapacityIndex
end

section
namespace WitegForest
private theorem future_eq (c : Config) (L : Nat) (tags : List Nat) :
    ((List.range 6).flatMap (fun j => candidates c (L * 2^j) tags)) =
      WitegSixSlabFloor.sixCandidates L c.w tags (WitegDonorFilter.permitted c.w) := by
  have starts : (List.range 6).map (fun j => L * 2^j) = WitegSixSlabFloor.slabStarts L := by
    change [L*1,L*2,L*4,L*8,L*16,L*32] = [L,2*L,4*L,8*L,16*L,32*L]
    simp [Nat.mul_comm]
  unfold WitegSixSlabFloor.sixCandidates
  rw [← starts, List.flatMap_map]
  rfl
theorem capacity_eq_proved_floors (c : Config) (L : Nat) (tags : List Nat)
    (positive : ∀ q ∈ tags, 0 < q) :
    capacity c L tags = Fraction.product (tags.map fun q =>
      ceiling (max (max L (2*q-1)) (WitegSixSlabFloor.tagFloor L c.Z c.w tags
        (WitegDonorFilter.permitted c.w) q))) := by
  unfold capacity
  rw [future_eq]
  apply congrArg Fraction.product
  apply List.map_congr_left
  intro q hq
  let future := WitegSixSlabFloor.sixCandidates L c.w tags (WitegDonorFilter.permitted c.w)
  let defaultFloor := WitegSixSlabFloor.cutoff L c.Z q
  change ceiling (max L (max (2*q-1) (WitegCapacityIndex.fastFloor tags q defaultFloor future))) =
    ceiling (max (max L (2*q-1)) (WitegCapacityIndex.referenceFloor tags q defaultFloor future))
  rw [WitegCapacityIndex.fast_eq_reference (positive q hq), Nat.max_assoc]
end WitegForest
end

section
namespace WitegForest
open WitegSixSlabFloor WitegRefinedPrices WitegTagCancellation
private theorem product_map (xs : List Nat) (f : Nat → Fraction) (g : Nat → Rat)
    (eq : ∀ q ∈ xs, Fraction.value (f q) = g q) :
    Fraction.ratProduct (xs.map f) = product g xs := by
  induction xs with
  | nil => rfl
  | cons q xs ih =>
    simp only [List.map_cons, Fraction.ratProduct, product, eq q (by simp),
      ih (fun t ht => eq t (List.mem_cons_of_mem _ ht))]
theorem capacity_value (c : Config) {tags : List Nat} {L : Nat} (hL : 2 ≤ L)
    (positive : ∀ q ∈ tags, 0 < q) :
    Fraction.value (capacity c L tags) = product (cost tags (fun q =>
      max (max L (2*q-1)) (tagFloor L c.Z c.w tags (WitegDonorFilter.permitted c.w) q))) tags := by
  let f := fun q => max (max L (2*q-1)) (tagFloor L c.Z c.w tags (WitegDonorFilter.permitted c.w) q)
  have flo (q : Nat) : 2 ≤ f q :=
    Nat.le_trans hL (Nat.le_trans (Nat.le_max_left ..) (Nat.le_max_left ..))
  rw [capacity_eq_proved_floors c L tags positive]
  change Fraction.value (Fraction.product (tags.map fun q => ceiling (f q))) = product (cost tags f) tags
  rw [Fraction.value_product]
  · apply product_map
    intro q hq
    simp only [cost, if_pos hq, Nat.max_eq_right (flo q), Fraction.value_eq_div, ceiling, cap]
  · intro x hx
    obtain ⟨q,_,rfl⟩ := List.mem_map.mp hx
    change 0 < f q - 1
    have := flo q
    omega
end WitegForest
end

section
namespace WitegForest
open WitegRefinedPrices WitegTagCancellation
theorem pending_le_capacity (c : Config) (stripped : Nat → Nat) {tags pending : List Nat}
    {L z : Nat} (hL : 2 ≤ L) (evenL : L % 2 = 0) (hw : 2 ≤ c.w)
    (distinct : (tags ++ pending).Nodup) (sizes : ∀ q ∈ tags ++ pending, 2 ≤ q)
    (prime : ∀ q ∈ tags ++ pending, ∀ d, d ∣ q → d = 1 ∨ d = q)
    (ledger : (pending.map stripped).prod ∣ tags.prod * pending.prod)
    (ground : ∀ p ∈ pending, L ≤ p ∧ WitegDonorFilter.permitted c.w p = true ∧
      ∃ k i j : Nat, 0 < k ∧ (c.w^i * (z^j * stripped p)) % 2 = 1 ∧
        p+1 = 2^k * (c.w^i * (z^j * stripped p)) ∧ (0 < j → min L c.Z ≤ z)) :
    product (fun p => ratio (max 2 p)) pending ≤ Fraction.value (capacity c L tags) *
      product (fun p => if stripped p = 1 then cap (max 2 p) else 1) pending := by
  rw [capacity_value c hL (fun q hq => Nat.lt_of_lt_of_le (by decide : 0 < 2)
    (sizes q (List.mem_append_left _ hq)))]
  exact WitegAllocatedMass.residual_abundance stripped hL evenL hw distinct sizes prime ledger ground
end WitegForest
end

section
namespace WitegBalance
open WitegForest
private theorem donor_products (ps : List Nat) (pos : ∀ p ∈ ps, 0 < p) :
    0 < ps.prod ∧ ps.prod ≤ (ps.map Nat.succ).prod := by
  induction ps with
  | nil => decide
  | cons p ps ih =>
    obtain ⟨positive,le⟩ := ih (fun q hq => pos q (List.mem_cons_of_mem _ hq))
    exact ⟨Nat.mul_pos (pos p (by simp)) positive, Nat.mul_le_mul (Nat.le_succ p) le⟩
theorem below_target {r : Fraction} {pending : List Nat} {m d a b : Nat}
    (h : Balanced r pending m d a b) (strict : d < m) (ha : 0 < a) :
    r.lt (⟨a,b⟩ : Fraction) = true := by
  have t : Fraction.Represents (⟨a,b⟩ : Fraction) a b :=
    ⟨h.targetDenominator,h.targetDenominator,rfl⟩
  apply (Fraction.lt_iff h.ratio t).mpr
  obtain ⟨positive,le⟩ := donor_products pending h.positive
  have order := Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right strict positive) (Nat.mul_le_mul_left m le)
  calc
    _ = a*(d*pending.prod)*b := by ac_rfl
    _ < a*(m*(pending.map Nat.succ).prod)*b :=
      Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left order ha) h.targetDenominator
    _ = _ := by ac_rfl
end WitegBalance
end

section
namespace WitegForest
theorem base_value (w zExp : Nat) (mode : Mode) (hw : 0 < w) :
    Fraction.value (makeConfig w zExp mode).base =
      Fraction.value (factor (2^128)) * Fraction.value (factor (w^32)) *
        Fraction.value (factor ((2^zExp)^2)) := by
  change Fraction.value (Fraction.product [factor (2^128),factor (w^32),factor ((2^zExp)^2)]) = _
  rw [Fraction.value_product]
  · simp only [Fraction.ratProduct,Rat.mul_one,Rat.mul_assoc]
  · intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact Nat.two_pow_pos 128
    · exact Nat.pow_pos hw
    · exact Nat.pow_pos (Nat.two_pow_pos _)
end WitegForest
end

section
namespace WitegForest
open Fraction
private theorem nonnegative (x : Fraction) : 0 ≤ value x := by
  unfold value
  rw [← Rat.divInt_ofNat]
  exact Rat.divInt_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
theorem factor_antitone {a b : Nat} (pa : 0 < a) (ord : a ≤ b) :
    value (factor b) ≤ value (factor a) := by
  apply Rat.not_lt.mp
  intro bad
  have lib := (value_lt (x:=factor a) (y:=factor b) pa (Nat.lt_of_lt_of_le pa ord)).mpr bad
  change decide ((a+1)*b < (b+1)*a) = true at lib
  simp only [decide_eq_true_eq,Nat.add_mul,Nat.one_mul,Nat.mul_comm b a] at lib
  omega
private theorem product_mono {a b A B : Rat} (l : a ≤ A) (r : b ≤ B) (b0 : 0 ≤ b) (A0 : 0 ≤ A) :
    a*b ≤ A*B :=
  Rat.le_trans (Rat.mul_le_mul_of_nonneg_right l b0) (Rat.mul_le_mul_of_nonneg_left r A0)
theorem actual_repeated_le_base {w z e a f g : Nat} (mode : Mode)
    (hw : 0<w) (hz : 2^e ≤ z) (ha : 128 ≤ a) (hf : 32 ≤ f) (hg : 2 ≤ g) :
    let u := 2^a
    let v := w^f
    let t := z^g
    value (⟨(u+1)*(v+1)*(t+1),u*v*t⟩ : Fraction) ≤ value (makeConfig w e mode).base := by
  have z0 := Nat.two_pow_pos e
  have x := factor_antitone (Nat.two_pow_pos 128) (Nat.pow_le_pow_right (by decide : 0<2) ha)
  have y := factor_antitone (Nat.pow_pos hw) (Nat.pow_le_pow_right hw hf)
  have zz : (2^e)^2 ≤ z^g := Nat.le_trans (Nat.pow_le_pow_left hz 2)
    (Nat.pow_le_pow_right (Nat.lt_of_lt_of_le z0 hz) hg)
  have t := factor_antitone (Nat.pow_pos z0) zz
  have xy := product_mono x y (nonnegative _) (nonnegative _)
  have xyz := product_mono xy t (nonnegative _)
    (Rat.mul_nonneg (nonnegative _) (nonnegative _))
  rw [base_value _ _ _ hw]
  simpa only [factor,value,Rat.mkRat_mul_mkRat,Int.natCast_mul] using xyz
end WitegForest
end

section
namespace WitegDispatchPos
open WitegForest WitegGenuineDispatch WitegRecordedBlock WitegTagCancellation WitegRefinedPrices
local instance : Std.Associative (α := Rat) (· * ·) := ⟨Rat.mul_assoc⟩
local instance : Std.Commutative (α := Rat) (· * ·) := ⟨Rat.mul_comm⟩
theorem base_pos (w e : Nat) (mode : Mode) (hw : 0<w) : 0<(makeConfig w e mode).base.den := by
  change 0<(Fraction.product [factor (2^128),factor (w^32),factor ((2^e)^2)]).den
  refine (Fraction.product_rep _ ?_).stored_pos
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact Nat.two_pow_pos _
  · exact Nat.pow_pos hw
  · exact Nat.pow_pos (Nat.two_pow_pos _)
theorem capacity_pos (c : Config) (L : Nat) (tags : List Nat) (hL : 2≤L)
    (ht : ∀q∈tags,0<q) : 0<(capacity c L tags).den := by
  rw [capacity_eq_proved_floors c L tags ht]
  refine (Fraction.product_rep _ ?_).stored_pos
  intro x hx
  obtain ⟨q,_,rfl⟩ := List.mem_map.mp hx
  change 0< max (max L (2*q-1)) _ - 1
  have bound : 2 ≤ max (max L (2*q-1)) (WitegSixSlabFloor.tagFloor L c.Z c.w tags
      (WitegDonorFilter.permitted c.w) q) :=
    Nat.le_trans hL (Nat.le_trans (Nat.le_max_left ..) (Nat.le_max_left ..))
  omega
end WitegDispatchPos
end

section
namespace WitegDispatchSound
open WitegDispatchPos
open WitegForest WitegGenuineDispatch WitegRecordedBlock WitegTagCancellation WitegRefinedPrices
local instance : Std.Associative (α := Rat) (· * ·) := ⟨Rat.mul_assoc⟩
local instance : Std.Commutative (α := Rat) (· * ·) := ⟨Rat.mul_comm⟩
theorem upper (mode : Mode) {w e z m d : Nat} {s : State} {ps : List Nat} {stripped : Nat→Nat}
    (ok : (makeConfig w e mode).valid=true) (hz : 2^e≤z) (strict : d< m)
    (live : Live (makeConfig w e mode) z m d stripped s ps)
    (ep : product (fun p => if stripped p=1 then cap (max 2 p) else 1) ps ≤ Fraction.value (terminalCap (makeConfig w e mode) (lowerAt s)))
    (repeated : mkRat m d ≤ Fraction.value (makeConfig w e mode).base) :
    let c := makeConfig w e mode
    let L := lowerAt s
    (Fraction.product [s.ratio,c.base,terminalCap c L,capacity c L s.tags]).lt target = false := by
  let c := makeConfig w e mode
  let L := lowerAt s
  let R := Fraction.value s.ratio
  let T := Fraction.value (terminalCap c L)
  let C := Fraction.value (capacity c L s.tags)
  let B := Fraction.value c.base
  let mult := mkRat m d
  let factors := [s.ratio,c.base,terminalCap c L,capacity c L s.tags]
  have hw := ((ConfigBudget.valid_iff w e mode).mp ok).1
  have hL : 2≤L := Nat.le_trans (by have := live.large; omega) (Nat.le_max_left ..)
  have cut (q) (hq : q∈ps) : L≤q := WitegBalanceJump.covers live.balance strict (by decide) (fun q hq => (live.ground q hq).1) q hq
  have evenL : L%2=0 := WitegBalanceJump.even_cutoff (by have := live.large; omega) live.even
  have tagpos (q) (hq : q∈s.tags) := (live.resources q (List.mem_append_left _ hq)).1
  have pos (x) (hx : x∈factors) : 0<x.den := by
    simp only [factors,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact live.balance.ratio.stored_pos
    · exact base_pos w e mode (by omega)
    · exact (terminalCap_value c hL (ConfigBudget.corrected_budget w e mode ok).1).1
    · exact capacity_pos c L s.tags hL tagpos
  have p := pending_le_capacity c stripped (z:=z) hL evenL hw live.pool live.sizes
    (fun q hq => (live.resources q hq).2) live.ledger (by
      intro q hq
      obtain ⟨_,perm,k,i,j,hk,odd,eq⟩ := live.ground q hq
      exact ⟨cut q hq,perm,k,i,j,hk,odd,eq,fun _ => Nat.le_trans (Nat.min_le_right ..) hz⟩)
  have ep_bound : product (fun p => ratio (max 2 p)) ps ≤ C*T :=
    Rat.le_trans p (Rat.mul_le_mul_of_nonneg_left ep (nonnegative _ _))
  have rb : R * product (fun p => ratio (max 2 p)) ps * mult = Fraction.value target :=
    exact_balance live.balance (fun p hp => live.sizes p (List.mem_append_right _ hp))
  have actual : Fraction.value target ≤ R*(B*(T*C)) := calc
    _ = R*product (fun p => ratio (max 2 p)) ps*mult := rb.symm
    _ ≤ R*(C*T)*mult := Rat.mul_le_mul_of_nonneg_right
      (Rat.mul_le_mul_of_nonneg_left ep_bound (nonnegative _ _)) (nonnegative m d)
    _ ≤ R*(C*T)*B := Rat.mul_le_mul_of_nonneg_left repeated
      (Rat.mul_nonneg (nonnegative _ _) (Rat.mul_nonneg (nonnegative _ _) (nonnegative _ _)))
    _ = _ := by ac_rfl
  have price : Fraction.value (Fraction.product factors) = R*(B*(T*C)) := by
    rw [Fraction.value_product factors pos]
    simp only [factors,Fraction.ratProduct,Rat.mul_one,R,T,C,B]
  change (Fraction.product factors).lt target=false
  cases h : (Fraction.product factors).lt target with
  | false => rfl
  | true =>
    have lt := (Fraction.value_lt (Fraction.product_rep factors pos).stored_pos (by decide : 0<target.den)).mp h
    exact False.elim ((Rat.not_le.mpr lt) (price.symm ▸ actual))
end WitegDispatchSound
end

section
namespace WitegDispatchCases
open WitegTreeTraversal
def accepted {S : Type} (D : Decision S) (Q : S→Prop) : Prop :=
    match D with
    | .lower | .upper => False
    | .cutoff => True
    | .children cs => none ∈ cs ∨ ∃t,some t∈cs ∧ Q t
theorem preserves {S : Type} (D : Decision S) (Q : S→Prop)
    (states : D=.cutoff ∨ ∃cs, D=.children cs)
    (child : ∀cs, D=.children cs → ∃t,some t∈cs ∧ Q t) :
    accepted D Q := by
  cases D with
  | lower => rcases states with e | ⟨_,e⟩ <;> cases e
  | upper => rcases states with e | ⟨_,e⟩ <;> cases e
  | cutoff => trivial
  | children cs => exact Or.inr (child cs rfl)
theorem closed {S : Type} (f : S→Decision S) (Q : S→Prop)
    (leaf : ∀s,Q s→ f s=.cutoff ∨ ∃cs, f s=.children cs)
    (branch : ∀s,Q s→ ∀cs, f s=.children cs → ∃t,some t∈cs ∧ Q t)
    (depth : Nat) (start : S) (zero : (visit f depth start).unresolved=0) : ¬Q start :=
  WitegTreeTraversal.excludes f Q (fun s hs => preserves (f s) Q (leaf s hs) (branch s hs)) depth start zero
end WitegDispatchCases
end

section
namespace WitegDispatchClassify
open WitegForest WitegGenuineDispatch
theorem remaining (c : Config) (s : State) (below : s.ratio.lt target = true)
    (top : (Fraction.product [s.ratio,c.base,terminalCap c (lowerAt s),capacity c (lowerAt s) s.tags]).lt target=false) :
    dispatch c s=.cutoff ∨ ∃cs,dispatch c s=.children cs := by
  unfold dispatch
  rw [below]
  simp only [Bool.not_true,Bool.false_eq_true,↓reduceIte]
  rw [top]
  simp only [Bool.false_eq_true,↓reduceIte]
  by_cases hit : (if c.residue then 2*lowerAt s > 4*c.Z-1 else lowerAt s ≥ c.Z)
  · rw [if_pos hit]
    exact Or.inl rfl
  · rw [if_neg hit]
    exact Or.inr ⟨_,rfl⟩
end WitegDispatchClassify
end

section
namespace WitegVisitSound
open WitegForest WitegGenuineDispatch
theorem excludes (c : Config) {z m d : Nat} (stripped : Nat→Nat)
    (strict : d< m) (hw : 2≤c.w) (hz : c.Z≤z) (residue : c.residue=true → z%3=2)
    (top : ∀s ps, Live c z m d stripped s ps →
      (Fraction.product [s.ratio,c.base,terminalCap c (lowerAt s),capacity c (lowerAt s) s.tags]).lt target=false)
    (depth : Nat) (start : State) (zero : (visit c depth start).unresolved=0) :
    ¬∃ps,Live c z m d stripped start ps := by
  let P : State→Prop := fun s => ∃ps,Live c z m d stripped s ps
  have remaining (s : State) (h : P s) : dispatch c s=.cutoff ∨ ∃cs,dispatch c s=.children cs := by
    obtain ⟨ps,live⟩ := h
    have below : s.ratio.lt target=true := WitegBalance.below_target live.balance strict (by decide)
    exact WitegDispatchClassify.remaining c s below (top s ps live)
  have child (s : State) (h : P s) (cs) (eq : dispatch c s=.children cs) :
      ∃t,some t∈cs ∧ P t := by
    obtain ⟨ps,live⟩ := h
    obtain ⟨t,ht,_,_,next⟩ := child_exists live strict hw hz residue eq
    exact ⟨t,ht,_,next⟩
  exact WitegDispatchCases.closed (dispatch c) P remaining child depth start zero
end WitegVisitSound
end

section
namespace WitegDispatchElimination
open WitegForest WitegGenuineDispatch
def rootState : State := ⟨2048,[31,223,607],Fraction.one⟩
theorem valid_and_zero (w e : Nat) (mode : Mode) (closed : (searchMode w e mode).unresolved=0) :
    let c := makeConfig w e mode
    c.valid=true ∧ (visit c (e+2) rootState).unresolved=0 := by
  let c := makeConfig w e mode
  change c.valid=true ∧ (visit c (e+2) rootState).unresolved=0
  change (if c.valid then visit c (e+2) rootState else {unresolved:=1}).unresolved=0 at closed
  cases h : c.valid with
  | true =>
    rw [if_pos h] at closed
    exact ⟨rfl,closed⟩
  | false =>
    rw [if_neg (by rw [h]; decide)] at closed
    contradiction
end WitegDispatchElimination
end

section
namespace WitegDispatchElimination
open WitegForest WitegGenuineDispatch WitegTagCancellation WitegRefinedPrices
theorem excludes (mode : Mode) {w e z a f g : Nat} {stripped : Nat→Nat}
    (closed : (searchMode w e mode).unresolved=0) (hz : 2^e≤z)
    (ha : 128≤a) (hf : 32≤f) (hg : 2≤g)
    (residue : (makeConfig w e mode).residue=true → z%3=2)
    (endpoints : ∀{m d s ps}, (makeConfig w e mode).valid=true → d< m →
      Live (makeConfig w e mode) z m d stripped s ps →
      product (fun p => if stripped p=1 then cap (max 2 p) else 1) ps ≤
        Fraction.value (terminalCap (makeConfig w e mode) (lowerAt s))) :
    ¬∃ps, Live (makeConfig w e mode) z ((2^a+1)*(w^f+1)*(z^g+1))
        (2^a*w^f*z^g) stripped rootState ps := by
  let c := makeConfig w e mode
  let m := (2^a+1)*(w^f+1)*(z^g+1)
  let d := 2^a*w^f*z^g
  obtain ⟨ok,zero⟩ := valid_and_zero w e mode closed
  have hw := ((ConfigBudget.valid_iff w e mode).mp ok).1
  have strict (u v t : Nat) : u*v*t < (u+1)*(v+1)*(t+1) :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_right t (Nat.mul_le_mul (Nat.le_succ u) (Nat.le_succ v)))
      (Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self t) (Nat.mul_pos (Nat.succ_pos u) (Nat.succ_pos v)))
  have dm : d< m := strict _ _ _
  have rep := actual_repeated_le_base mode (by omega : 0<w) hz ha hf hg
  exact WitegVisitSound.excludes c stripped dm hw hz residue
    (fun _ _ live => WitegDispatchSound.upper mode ok hz dm live (endpoints ok dm live) rep) (e+2) rootState zero
theorem ordinary {w e z a f g : Nat} {stripped : Nat→Nat}
    (closed : (searchMode w e .ordinary).unresolved=0) (hz : 2^e≤z)
    (ha : 128≤a) (hf : 32≤f) (hg : 2≤g) :
    ¬∃ps, Live (makeConfig w e .ordinary) z ((2^a+1)*(w^f+1)*(z^g+1))
        (2^a*w^f*z^g) stripped rootState ps :=
  excludes .ordinary closed hz ha hf hg (by intro h; contradiction)
    (fun ok strict live => WitegOrdinaryTerminals.endpoints ok hz strict live)
end WitegDispatchElimination
end

section
namespace WitegHiddenSixHoles
open WitegHiddenGeometric WitegHiddenBoxes WitegHiddenSum WitegForest.BudgetGeometric
def holes : List Index := [(0,0,1),(2,0,1),(4,0,1),(6,0,1),(8,0,1),(10,0,1)]
private theorem facts {x : Index} (mem : x∈holes) : 2^(x.1+1)%3=2 ∧ x.2.1=0 ∧ x.2.2=1 := by
  simp only [holes,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
theorem holes_weight (r s : Rat) : sumBy (weight r s) holes=(1365/1024:Rat)*s := by
  let coefficient := fun x : Index => (1/2:Rat)^x.1
  have align (xs : List Index) (valid : ∀x∈xs,x∈holes) :
      sumBy (weight r s) xs = sumBy coefficient xs * s := by
    induction xs with
    | nil => exact (Rat.zero_mul _).symm
    | cons x xs ih =>
      obtain ⟨_,hi,hj⟩ := facts (valid x (by simp))
      have rest (y : Index) (hy : y∈xs) := valid y (List.mem_cons_of_mem _ hy)
      simp only [sumBy,weight,hi,hj,Rat.pow_zero,Rat.pow_one,Rat.mul_one,ih rest,Rat.add_mul,coefficient]
  rw [align holes (fun _ h=>h)]
  exact congrArg (·*s) (show sumBy coefficient holes=(1365/1024:Rat) by decide +kernel)
theorem excludes_holes {w z : Nat} (residue : z%3=2) {donors : List Nat}
    (prime : ∀p∈donors,∀d,d∣p→d=1 ∨ d=p) (large : ∀p∈donors,3<p) :
    ∀x∈holes,val w z x∉donors.map Nat.succ := by
  intro x hx mem
  obtain ⟨p,hp,eq⟩ := List.mem_map.mp mem
  obtain ⟨binary,hi,hj⟩ := facts hx
  have mod := congrArg (·%3) eq
  simp only [val,hi,hj,Nat.pow_zero,Nat.pow_one,Nat.one_mul,Nat.mul_mod (2^(x.1+1)) z,
    binary,residue] at mod
  have dvd : 3∣p := Nat.dvd_of_mod_eq_zero (by omega)
  have := prime p hp 3 dvd
  have := large p hp
  omega
theorem hidden_mass {w z Z K I : Nat} {donors : List Nat} (hw : 1<w) (hZ : 1<Z) (order : Z≤z)
    (nd : donors.Nodup) (choose : ∀p∈donors,∃x,p+1=val w z x ∧ omitted K I x)
    (residue : z%3=2) (prime : ∀p∈donors,∀d,d∣p→d=1 ∨ d=p) (large : ∀p∈donors,3<p) :
    WitegTerminalEuler.mass donors ≤ budget K I (1/(w:Rat)) (1/(Z:Rat)) -
      correctionValue Z .sixHoles := by
  have out (x : Index) (hx : x∈holes) : omitted K I x := Or.inl (by rw [(facts hx).2.2]; decide)
  have res := hidden_mass_with_holes hw hZ order nd choose holes (by decide +kernel) out
    (excludes_holes residue prime large)
  rw [holes_weight] at res
  exact Rat.le_sub_iff.mpr res
end WitegHiddenSixHoles
end

section
namespace WitegSixHoleTerminals
open WitegForest ConfigBudget WitegGenuineDispatch
open WitegTagCancellation WitegRefinedPrices
def possible (w e L : Nat) := (makeConfig w e .sixHoles).terminals.filter (fun p => decide (L≤p))
def hidden (w e L : Nat) (stripped : Nat → Nat) (ps : List Nat) :=
  (ps.filter (fun p => decide (stripped p=1))).filter (fun p => !(possible w e L).contains p)
theorem mass {w e z m d : Nat} {s : State} {ps : List Nat} {stripped : Nat→Nat}
    (ok : (makeConfig w e .sixHoles).valid=true) (hz : 2^e≤z) (residue : z%3=2) (strict : d< m)
    (live : Live (makeConfig w e .sixHoles) z m d stripped s ps) :
    WitegTerminalEuler.mass (hidden w e (lowerAt s) stripped ps) ≤
    BudgetGeometric.budget (kLimit (2^e)) (iLimit w (2^e)) (1/(w:Rat)) (1/((2^e:Nat):Rat)) -
      BudgetGeometric.correctionValue (2^e) .sixHoles := by
  let c := makeConfig w e .sixHoles
  have guards := (valid_iff w e .sixHoles).mp ok
  have nd : ps.Nodup := live.pool.sublist (List.sublist_append_right s.tags ps)
  have mem (p) (h : p∈hidden w e (lowerAt s) stripped ps) : p∈ps :=
    (List.mem_filter.mp (List.mem_filter.mp h).1).1
  apply WitegHiddenSixHoles.hidden_mass guards.1 guards.2.1 hz
    ((nd.sublist List.filter_sublist).sublist List.filter_sublist) _ residue
    (fun p hp => (live.resources p (List.mem_append_right _ (mem p hp))).2)
    (fun p hp => Nat.lt_of_lt_of_le live.large (live.ground p (mem p hp)).1)
  intro p h
  obtain ⟨hm,miss⟩ := List.mem_filter.mp h
  obtain ⟨hp,strip⟩ := List.mem_filter.mp hm
  have zero : stripped p=1 := of_decide_eq_true strip
  have notListed : p∉possible w e (lowerAt s) := by simpa using miss
  have cutoff : lowerAt s ≤ p := WitegBalanceJump.covers live.balance strict (by decide)
    (fun q hq => (live.ground q hq).1) p hp
  have off : p∉c.terminals := fun member => notListed (List.mem_filter.mpr ⟨member,decide_eq_true cutoff⟩)
  obtain ⟨_,perm,k,i,j,hk,_,representation⟩ := live.ground p hp
  change p+1=2^k*(w^i*(z^j*stripped p)) at representation
  have form : p+1=2^k*(w^i*z^j) := by simpa only [zero,Nat.mul_one] using representation
  refine ⟨(k-1,i,j),?_,?_⟩
  · change p+1=2^(k-1+1)*(w^i*z^j)
    simpa only [show k-1+1=k by omega] using form
  · change 0<j ∨ iLimit w (2^e)< i ∨ kLimit (2^e)≤k-1
    by_cases hj : j=0
    · by_cases hi : i≤ iLimit w (2^e)
      · by_cases hK : k≤kLimit (2^e)
        · exact False.elim (off (WitegOrdinaryTerminals.bounded_mem .sixHoles hk hK hi
            (by simpa only [hj,Nat.pow_zero,Nat.mul_one] using form) perm))
        · omega
      · omega
    · omega
private theorem catalog_product (xs : List Nat) :
    Fraction.ratProduct (xs.map ceiling) = product cap xs := by
  induction xs with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.map_cons,Fraction.ratProduct,product,ih,Fraction.value_eq_div,ceiling,cap]
theorem endpoints {w e z m d : Nat} {s : State} {ps : List Nat} {stripped : Nat→Nat}
    (ok : (makeConfig w e .sixHoles).valid=true) (hz : 2^e≤z) (residue : z%3=2) (strict : d< m)
    (live : Live (makeConfig w e .sixHoles) z m d stripped s ps) :
    product (fun p => if stripped p=1 then cap (max 2 p) else 1) ps ≤
      Fraction.value (terminalCap (makeConfig w e .sixHoles) (lowerAt s)) := by
  let c := makeConfig w e .sixHoles
  have L2 : 2≤lowerAt s := Nat.le_trans (by have := live.large; omega) (Nat.le_max_left ..)
  have vc (p) (h : p∈possible w e (lowerAt s)) : 1<p :=
    Nat.le_trans L2 (of_decide_eq_true (List.mem_filter.mp h).2)
  have nd : ps.Nodup := live.pool.sublist (List.sublist_append_right s.tags ps)
  have mh := mass ok hz residue strict live
  have main := WitegTerminalEuler.endpoint_bound stripped ps (possible w e (lowerAt s)) w e .sixHoles ok nd
    (fun p hp => live.sizes p (List.mem_append_right _ hp)) vc (by
      simpa only [hidden] using mh)
  have pos := corrected_budget w e .sixHoles ok
  change _ ≤ Fraction.value (terminalCap c (lowerAt s))
  rw [(terminalCap_value c L2 pos.1).2,catalog_product,Rat.mul_comm]
  exact main
end WitegSixHoleTerminals
end

section
namespace WitegDispatchElimination
open WitegForest WitegGenuineDispatch
theorem sixHoles {w e z a f g : Nat} {stripped : Nat → Nat}
    (closed : (searchMode w e .sixHoles).unresolved = 0)
    (hz : 2^e ≤ z) (residue : z % 3 = 2)
    (ha : 128 ≤ a) (hf : 32 ≤ f) (hg : 2 ≤ g) :
    ¬ ∃ ps, Live (makeConfig w e .sixHoles) z ((2^a+1)*(w^f+1)*(z^g+1))
        (2^a*w^f*z^g) stripped rootState ps :=
  excludes .sixHoles closed hz ha hf hg (fun _ => residue)
    (fun ok strict live => WitegSixHoleTerminals.endpoints ok hz residue strict live)
end WitegDispatchElimination
end

section
namespace WitegTrialPrime
def trialFactors : List Nat := (List.range 158).map Nat.succ
private theorem mem_factors {d : Nat} : d ∈ trialFactors ↔ 0 < d ∧ d ≤ 158 := by
  constructor
  · intro h
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
    have := List.mem_range.mp hi
    omega
  · rintro ⟨pos,bound⟩
    exact List.mem_map.mpr ⟨d-1,List.mem_range.mpr (by omega),by omega⟩
private theorem product_eq : trialFactors.prod = WitegMaskTables.trial := by decide +kernel
private theorem member_divides {d : Nat} {xs : List Nat} (h : d ∈ xs) : d ∣ xs.prod := by
  induction xs with
  | nil => simp at h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.dvd_mul_right _ _
    · exact Nat.dvd_mul_left_of_dvd (ih h) _
private theorem coprime_product (q : Nat) (xs : List Nat) (h : ∀ x ∈ xs, q.Coprime x) :
    q.Coprime xs.prod := by
  induction xs with
  | nil => exact Nat.gcd_one_right q
  | cons x xs ih => exact (h x (by simp)).mul_right (ih (fun t ht => h t (List.mem_cons_of_mem _ ht)))
theorem gcd_iff_prime_def {q : Nat} (lo : 2626 ≤ q) (hi : q ≤ 24989) :
    q.gcd WitegMaskTables.trial = 1 ↔ 2 ≤ q ∧ ∀ m < q, m ∣ q → m = 1 := by
  constructor
  · intro ok
    refine ⟨by omega,?_⟩
    intro m less divides
    by_cases one : m = 1
    · exact one
    obtain ⟨n,eq⟩ := divides
    have mp : 2 ≤ m := by
      by_cases h : m=0
      · simp [h] at eq; omega
      · omega
    have np : 2 ≤ n := by
      by_cases h : n=0
      · simp [h] at eq; omega
      · by_cases j : n=1
        · simp [j] at eq; omega
        · omega
    have witness : ∃ d, 2≤d ∧ d≤158 ∧ d∣q := by
      by_cases h : m≤158
      · exact ⟨m,mp,h,⟨n,eq⟩⟩
      · have short : n≤158 := by
          by_cases h' : n≤158
          · exact h'
          · have wide := Nat.mul_le_mul (by omega : 159≤ m) (by omega : 159≤n)
            omega
        exact ⟨n,np,short,⟨m,by rw [eq,Nat.mul_comm]⟩⟩
    obtain ⟨d,hd,top,dq⟩ := witness
    have dtrial : d∣WitegMaskTables.trial := product_eq ▸ member_divides (mem_factors.mpr ⟨by omega,top⟩)
    have both := Nat.dvd_gcd dq dtrial
    rw [ok] at both
    have := Nat.le_of_dvd (by decide : 0<1) both
    omega
  · rintro ⟨_,prime⟩
    rw [← product_eq]
    apply coprime_product
    intro x hx
    obtain ⟨pos,short⟩ := mem_factors.mp hx
    have small := Nat.le_of_dvd pos (Nat.gcd_dvd_right q x)
    exact prime _ (by omega) (Nat.gcd_dvd_left q x)
end WitegTrialPrime
end

section
namespace WitegBoundedPrimeRank
theorem rank_eq {prime : Nat → Prop} [DecidablePred prime]
    (spec : ∀ q : Nat, prime q ↔ 2 ≤ q ∧ ∀ m < q, m ∣ q → m = 1)
    {w : Nat} (lo : 2626 ≤ w) (hi : w ≤ 24989) (mod4 : w%4 = 1) (hp : prime w) :
    WitegMaskTables.registeredMask.testBit
      ((List.range w).countP (fun q => decide (2626 ≤ q ∧ q%4=1 ∧ prime q))) = WitegMaskTables.kept w := by
  have equiv (q : Nat) (high : q ≤ 24989) :
      WitegMaskTables.eligible q = true ↔ 2626 ≤ q ∧ q%4=1 ∧ prime q := by
    simp only [WitegMaskTables.eligible,decide_eq_true_eq]
    constructor
    · rintro ⟨low,r,good⟩
      exact ⟨low,r,(spec q).mpr ((WitegTrialPrime.gcd_iff_prime_def low high).mp good)⟩
    · rintro ⟨low,r,good⟩
      exact ⟨low,r,(WitegTrialPrime.gcd_iff_prime_def low high).mpr ((spec q).mp good)⟩
  have counts : (List.range w).countP (fun q => decide (2626 ≤ q ∧ q%4=1 ∧ prime q)) =
      WitegRankScan.rank WitegMaskTables.eligible w := by
    apply List.countP_congr
    intro q hq
    have below := List.mem_range.mp hq
    simpa only [decide_eq_true_eq] using (equiv q (by omega)).symm
  rw [counts]
  exact WitegMaskTables.mask_eq_kept hi ((equiv w hi).mpr ⟨lo,mod4,hp⟩)
theorem residue_of_height {w s : Nat} (lo : 1 ≤ w) (hs : 1 ≤ s) (h : 2^(s+1) ∣ w-1) :
    w % 4 = 1 := by
  have pow : 4 ∣ 2^(s+1) := Nat.pow_dvd_pow 2 (by omega : 2≤ s+1)
  have mod := Nat.mod_eq_zero_of_dvd (Nat.dvd_trans pow h)
  omega
end WitegBoundedPrimeRank
end

section
namespace WitegPrimeMask
theorem prime_iff_gcd {q : ℕ} (lo : 2626 ≤ q) (hi : q ≤ 24989) :
    q.Prime ↔ Nat.gcd q WitegMaskTables.trial = 1 :=
  Nat.prime_def_lt.trans (WitegTrialPrime.gcd_iff_prime_def lo hi).symm
theorem registered_rank {w : ℕ} (lo : 2626 ≤ w) (hi : w ≤ 24989)
    (residue : w % 4 = 1) (hp : w.Prime) :
    WitegMaskTables.registeredMask.testBit
      ((List.range w).countP (fun q => decide (2626 ≤ q ∧ q % 4 = 1 ∧ q.Prime))) =
      WitegMaskTables.kept w :=
  WitegBoundedPrimeRank.rank_eq (prime := Nat.Prime) (fun _ => Nat.prime_def_lt) lo hi residue hp
theorem at_registered_height {w s : ℕ} (lo : 2626 ≤ w) (hi : w ≤ 24989)
    (hp : w.Prime) (hs : 1 ≤ s) (hd : 2^(s+1) ∣ w-1) :
    WitegMaskTables.registeredMask.testBit
      ((List.range w).countP (fun q => decide (2626 ≤ q ∧ q % 4 = 1 ∧ q.Prime))) =
      WitegMaskTables.kept w :=
  registered_rank lo hi (WitegBoundedPrimeRank.residue_of_height (by omega) hs hd) hp
end WitegPrimeMask
end

section
namespace WitegSurvivorHeight
open WitegMaskTables
private theorem check512 : (List.range 49).all (fun k =>
    let w := 512*k+1
    !eligible w || !kept w || decide
      (w = 7681 ∨ w = 11777 ∨ w = 13313 ∨ w = 15361)) = true := by
  decide +kernel
theorem surviving_height {w s : Nat} (lo : 2626 ≤ w) (hi : w ≤ 24989)
    (hp : w.Prime) (hs : 1 ≤ s) (hd : 2^(s+1) ∣ w-1) (survives : kept w = true) :
    s ≤ 9 ∧ (8 ≤ s → w ∈ ([7681,11777,13313,15361] : List Nat)) ∧
    (9 ≤ s → w = 13313 ∨ w = 15361) := by
  by_cases h8 : 8 ≤ s
  · have hd512 : 512 ∣ w-1 := Nat.dvd_trans (Nat.pow_dvd_pow 2 (by omega : 9≤ s+1)) hd
    obtain ⟨k,hk⟩ := hd512
    have eqw : w = 512*k+1 := by omega
    have eligiblew : eligible w = true := decide_eq_true ⟨lo,
      WitegBoundedPrimeRank.residue_of_height (by omega) hs hd,
      (WitegPrimeMask.prime_iff_gcd lo hi).mp hp⟩
    have pass := List.all_eq_true.mp check512 k (List.mem_range.mpr (by omega))
    dsimp only at pass
    rw [← eqw, eligiblew, survives] at pass
    have candidates : w = 7681 ∨ w = 11777 ∨ w = 13313 ∨ w = 15361 := of_decide_eq_true pass
    have bad (h10 : 10 ≤ s) : False := by
      have h2048 : 2048 ∣ w-1 := Nat.dvd_trans (Nat.pow_dvd_pow 2 (by omega : 11≤ s+1)) hd
      rcases candidates with h|h|h|h <;> rw [h] at h2048 <;> revert h2048 <;> decide +kernel
    refine ⟨Nat.le_of_not_gt bad, fun _ => ?_, fun h9 => ?_⟩
    · simpa only [List.mem_cons,List.not_mem_nil,or_false] using candidates
    · have h1024 : 1024 ∣ w-1 := Nat.dvd_trans (Nat.pow_dvd_pow 2 (by omega : 10≤ s+1)) hd
      rcases candidates with h|h|h|h
      · rw [h] at h1024
        exact False.elim ((by decide : ¬1024 ∣ 7681-1) h1024)
      · rw [h] at h1024
        exact False.elim ((by decide : ¬1024 ∣ 11777-1) h1024)
      · exact Or.inl h
      · exact Or.inr h
  · exact ⟨by omega, fun h => (h8 h).elim, fun h => (h8 (by omega)).elim⟩
theorem registered_survivor {w s : Nat} (lo : 2626 ≤ w) (hi : w ≤ 24989)
    (hp : w.Prime) (hs : 1 ≤ s) (hd : 2^(s+1) ∣ w-1) (survives : kept w = true) :
    registeredMask.testBit
      ((List.range w).countP (fun q => decide (2626≤q ∧ q%4=1 ∧ q.Prime))) = true ∧
    s ≤ 9 ∧ (8 ≤ s → w ∈ ([7681,11777,13313,15361] : List Nat)) ∧
    (9 ≤ s → w = 13313 ∨ w = 15361) :=
  ⟨(WitegPrimeMask.at_registered_height lo hi hp hs hd).trans survives,
    surviving_height lo hi hp hs hd survives⟩
end WitegSurvivorHeight
end

section
namespace WitegRegisteredH3Candidate
open WitegForest WitegGenuineDispatch WitegDispatchElimination
def RejectedSearches : Prop :=
  ∀ w : ℕ, 2626 ≤ w → w ≤ 24989 → w.Prime → w % 4 = 1 →
    WitegMaskTables.kept w = false →
    ∃ e : ℕ, e ≤ 53 ∧
      ((searchMode w e .ordinary).unresolved = 0 ∨
       (searchMode w e .sixHoles).unresolved = 0)
theorem registered_of_rejected_searches (closed : RejectedSearches) :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R2_H1_R1_H1_R1.H3 := by
  intro n w z s inputs lo large residue binary multiple height divisor
  obtain ⟨unit,rep,wlo,whi,zlo,forced,small⟩ := inputs
  obtain ⟨wp,_,w2⟩ := (rep w).mpr (Or.inl rfl)
  cases keptEq : WitegMaskTables.kept w with
  | true =>
    exact WitegSurvivorHeight.registered_survivor lo whi wp height divisor keptEq
  | false =>
    exfalso
    obtain ⟨e,he,search⟩ := closed w lo whi wp
      (WitegBoundedPrimeRank.residue_of_height (by omega) height divisor) keptEq
    have floor : 2^e ≤ z := (Nat.pow_le_pow_right (by decide : 0 < 2) he).trans large
    have hn : n≠0 := unit.2.ne'
    obtain ⟨zp,_,z2⟩ := (rep z).mpr (Or.inr rfl)
    have powerw : 2≤n.factorization w := (wp.pow_dvd_iff_le_factorization hn).mp w2
    have exponentW : 32≤n.factorization w := Nat.le_of_dvd (by omega) multiple
    have exponentZ : 2≤n.factorization z := (zp.pow_dvd_iff_le_factorization hn).mp z2
    have exponent2 : 128≤n.factorization 2 := by rwa [Nat.factorization_def n Nat.prime_two]
    let stripped := fun p => OrdinaryProduct.strip w z (p+1)
    have root (mode : Mode) :
        ∃ ps, Live (makeConfig w e mode) z
          ((2^n.factorization 2+1)*(w^n.factorization w+1)*(z^n.factorization z+1))
          (2^n.factorization 2*w^n.factorization w*z^n.factorization z) stripped rootState ps :=
      ⟨WitegRegisteredStart.pending n w z,
        WitegRegisteredLive.initial (makeConfig w e mode) rfl unit rep wlo whi zlo forced small binary⟩
    rcases search with ordinary | holes
    · exact WitegDispatchElimination.ordinary (stripped:=stripped) ordinary floor
        exponent2 exponentW exponentZ (root .ordinary)
    · exact WitegDispatchElimination.sixHoles (stripped:=stripped) holes floor residue
        exponent2 exponentW exponentZ (root .sixHoles)
end WitegRegisteredH3Candidate
end

section
namespace WitegRejectedCover
theorem rejectedSearches_of_rows (closed : RowsClosed) :
    WitegRegisteredH3Candidate.RejectedSearches :=
  registered_premise_of_rows closed
theorem registered_of_rows (closed : RowsClosed) :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R2_H1_R1_H1_R1.H3 :=
  WitegRegisteredH3Candidate.registered_of_rejected_searches (rejectedSearches_of_rows closed)
end WitegRejectedCover
end

#print axioms WitegRegisteredStart.initial_state
#print axioms WitegRegisteredBalance.from_registered
#print axioms WitegRegisteredLive.initial
#print axioms WitegNumericInstructions.finish
#print axioms WitegRejectedCover.registered_of_rows

end

/- Module body: lemmas.H3ResidualF2f3.Composition -/
section

/-!+# Exact residual composition for bounded H3 evaluation

The inherited original decoder remains the denotation of every pending item.
An exhausted segment returns all remaining work and certificate code; it is
not acceptance. Every original child and its remaining depth is retained.

Original search/action mathematics: witeg4 and the inherited contributors.
Original numeric verifier and certificates: d425 and credited contributors.
Worklist organization: ced9. Exact residual composition: sess-20261211-2242-f2f3.
-/

namespace H3ResidualF2f3

open WitegForest WitegDirective WitegStrictPools

abbrev Item := Nat × Option State
abbrev Cursor := List Item × Nat

/-- Execute the pending list using only the unchanged original decoder. -/
def residual (P : Nat → Nat → Bool) (price : Nat → Fraction) (c : Config) :
    List Item → Nat → Option Nat
  | [], code => some code
  | (_, none) :: _, _ => none
  | (depth, some s) :: rest, code =>
    (WitegPricesRun.decode P price c depth s code).bind (residual P price c rest)

/-- Stop after at most `fuel` original actions, retaining the complete cursor. -/
def advance (P : Nat → Nat → Bool) (price : Nat → Fraction) (c : Config) :
    Nat → List Item → Nat → Option Cursor
  | 0, pending, code => some (pending, code)
  | _ + 1, [], code => some ([], code)
  | _ + 1, (_, none) :: _, _ => none
  | _ + 1, (0, some _) :: _, _ => none
  | fuel + 1, (depth + 1, some s) :: rest, code =>
    forceState s fun state => forceNat (code / 9) fun tail =>
      match WitegPricesRun.action P price c state (code % 9) with
      | .failed => none
      | .done => advance P price c fuel rest tail
      | .next xs => advance P price c fuel (xs.map (fun x => (depth, x)) ++ rest) tail

theorem residual_singleton (P : Nat → Nat → Bool) (price : Nat → Fraction)
    (c : Config) (depth : Nat) (s : State) (code : Nat) :
    residual P price c [(depth, some s)] code =
      WitegPricesRun.decode P price c depth s code := by
  exact Option.bind_fun_some _

/-- Splicing all children is exactly the original child continuation. -/
theorem child_splice (P : Nat → Nat → Bool) (price : Nat → Fraction)
    (c : Config) (depth : Nat) (xs : List (Option State)) (rest : List Item)
    (code : Nat) :
    residual P price c (xs.map (fun x => (depth, x)) ++ rest) code =
      (children (WitegPricesRun.decode P price c depth) xs code).bind
        (residual P price c rest) := by
  induction xs generalizing code with
  | nil => rfl
  | cons x xs ih =>
    cases x with
    | none => rfl
    | some s =>
      simp only [List.map_cons, List.cons_append, residual, children]
      cases hd : WitegPricesRun.decode P price c depth s code with
      | none => rfl
      | some tail => exact ih tail

/-- The original decoder's forced arguments do not change its step equation. -/
theorem decode_succ (P : Nat → Nat → Bool) (price : Nat → Fraction)
    (c : Config) (depth : Nat) (s : State) (code : Nat) :
    WitegPricesRun.decode P price c (depth + 1) s code =
      match WitegPricesRun.action P price c s (code % 9) with
      | .failed => none
      | .done => some (code / 9)
      | .next xs => children (WitegPricesRun.decode P price c depth) xs (code / 9) := by
  simp only [WitegPricesRun.decode, forceState_eq, forceNat_eq]
  rfl

/-- A checked finite segment preserves the exact residual computation. -/
theorem advance_preserves_residual (P : Nat → Nat → Bool)
    (price : Nat → Fraction) (c : Config) (fuel : Nat)
    (pending : List Item) (code : Nat) (pending' : List Item) (code' : Nat)
    (h : advance P price c fuel pending code = some (pending', code')) :
    residual P price c pending code = residual P price c pending' code' := by
  induction fuel generalizing pending code pending' code' with
  | zero =>
    cases h
    rfl
  | succ fuel ih =>
    cases pending with
    | nil =>
      cases h
      rfl
    | cons item rest =>
      rcases item with ⟨depth, child⟩
      cases child with
      | none => contradiction
      | some s =>
        cases depth with
        | zero => contradiction
        | succ depth =>
          simp only [advance, forceState_eq, forceNat_eq] at h
          cases ha : WitegPricesRun.action P price c s (code % 9) with
          | failed =>
            rw [ha] at h
            contradiction
          | done =>
            rw [ha] at h
            simp only [residual, decode_succ, ha, Option.bind_some]
            exact ih rest (code / 9) pending' code' h
          | next xs =>
            rw [ha] at h
            simp only [residual, decode_succ, ha]
            rw [← child_splice]
            exact ih (xs.map (fun x => (depth, x)) ++ rest) (code / 9) pending' code' h

/-- Two independently checked segments compose without evaluating their union. -/
theorem compose_segments (P : Nat → Nat → Bool) (price : Nat → Fraction)
    (c : Config) (fuel₁ fuel₂ : Nat) (pending middle final : List Item)
    (code middleCode finalCode : Nat)
    (first : advance P price c fuel₁ pending code = some (middle, middleCode))
    (second : advance P price c fuel₂ middle middleCode = some (final, finalCode)) :
    residual P price c pending code = residual P price c final finalCode :=
  (advance_preserves_residual P price c fuel₁ pending code middle middleCode first).trans
    (advance_preserves_residual P price c fuel₂ middle middleCode final finalCode second)

/-- A terminating segment yields the original decoder's exact returned code. -/
theorem decode_of_advance (P : Nat → Nat → Bool) (price : Nat → Fraction)
    (c : Config) (fuel depth : Nat) (s : State) (code finalCode : Nat)
    (h : advance P price c fuel [(depth, some s)] code = some ([], finalCode)) :
    WitegPricesRun.decode P price c depth s code = some finalCode := by
  have same := advance_preserves_residual P price c fuel [(depth, some s)] code [] finalCode h
  rw [residual_singleton] at same
  exact same

/-- Close a prior segment using any exact proof of the remaining decoder work. -/
theorem decode_of_segment_and_residual (P : Nat → Nat → Bool)
    (price : Nat → Fraction) (c : Config) (fuel depth : Nat) (s : State)
    (code : Nat) (pending : List Item) (nextCode finalCode : Nat)
    (segment : advance P price c fuel [(depth, some s)] code = some (pending, nextCode))
    (finish : residual P price c pending nextCode = some finalCode) :
    WitegPricesRun.decode P price c depth s code = some finalCode := by
  have same := advance_preserves_residual P price c fuel [(depth, some s)] code pending nextCode segment
  rw [residual_singleton] at same
  exact same.trans finish

/-- Composed residual completion restores the original Boolean run, with its
unchanged configuration checks and price expression. -/
theorem run_of_residual (P : Nat → Nat → Bool) (w e : Nat) (mode : Mode)
    (cut code : Nat)
    (valid : (makeConfig w e mode).valid = true)
    (positive : 0 < w) (cutoff : 4 < cut)
    (denominator : 0 < (makeConfig w e mode).tailCap.den)
    (h : residual P
      (WitegRawTerminals.valueAt (makeConfig w e mode).tailCap
        (WitegDyadicFast.fastTable w e cut))
      (makeConfig w e mode)
      [(e + 2, some ⟨2048, [31, 223, 607], Fraction.one⟩)] code = some 0) :
    WitegDyadicSingle.run P w e mode cut code = true := by
  rw [residual_singleton] at h
  simp only [WitegDyadicSingle.run, WitegDyadicDirective.forceConfig_eq,
    WitegDyadicDirective.forcePacket_eq, WitegPriceCache.withTable_eq,
    Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  exact ⟨⟨valid, positive, cutoff, denominator⟩, h⟩

/-- A terminating segment is a special case of exact residual completion. -/
theorem run_of_advance (P : Nat → Nat → Bool) (w e : Nat) (mode : Mode)
    (cut code fuel : Nat)
    (valid : (makeConfig w e mode).valid = true)
    (positive : 0 < w) (cutoff : 4 < cut)
    (denominator : 0 < (makeConfig w e mode).tailCap.den)
    (h : advance P
      (WitegRawTerminals.valueAt (makeConfig w e mode).tailCap
        (WitegDyadicFast.fastTable w e cut))
      (makeConfig w e mode) fuel
      [(e + 2, some ⟨2048, [31, 223, 607], Fraction.one⟩)] code = some ([], 0)) :
    WitegDyadicSingle.run P w e mode cut code = true :=
  run_of_residual P w e mode cut code valid positive cutoff denominator
    (advance_preserves_residual P _ _ fuel _ code [] 0 h)

/-- Arbitrarily composed segment equalities conclude the unchanged packed
test directly; the combined segment need never be evaluated again. -/
theorem test_of_residual (mode : Mode) (w cell : Nat)
    (valid : (makeConfig w 53 mode).valid = true)
    (positive : 0 < w) (cutoff : 4 < 2 ^ (cell % 128))
    (denominator : 0 < (makeConfig w 53 mode).tailCap.den)
    (h : residual WitegSingleExceptions.filter
      (WitegRawTerminals.valueAt (makeConfig w 53 mode).tailCap
        (WitegDyadicFast.fastTable w 53 (2 ^ (cell % 128))))
      (makeConfig w 53 mode)
      [(55, some ⟨2048, [31, 223, 607], Fraction.one⟩)]
      (WitegNumericInstructions.expand (cell >>> 7)) = some 0) :
    WitegNumericInstructions.test mode w cell = true :=
  run_of_residual WitegSingleExceptions.filter w 53 mode (2 ^ (cell % 128))
    (WitegNumericInstructions.expand (cell >>> 7)) valid positive cutoff denominator h

/-- The endpoint is the original exact packed test, not only search closure. -/
theorem test_of_advance (mode : Mode) (w cell fuel : Nat)
    (valid : (makeConfig w 53 mode).valid = true)
    (positive : 0 < w) (cutoff : 4 < 2 ^ (cell % 128))
    (denominator : 0 < (makeConfig w 53 mode).tailCap.den)
    (h : advance WitegSingleExceptions.filter
      (WitegRawTerminals.valueAt (makeConfig w 53 mode).tailCap
        (WitegDyadicFast.fastTable w 53 (2 ^ (cell % 128))))
      (makeConfig w 53 mode) fuel
      [(55, some ⟨2048, [31, 223, 607], Fraction.one⟩)]
      (WitegNumericInstructions.expand (cell >>> 7)) = some ([], 0)) :
    WitegNumericInstructions.test mode w cell = true :=
  run_of_advance WitegSingleExceptions.filter w 53 mode (2 ^ (cell % 128))
    (WitegNumericInstructions.expand (cell >>> 7)) fuel valid positive cutoff denominator h

end H3ResidualF2f3

end

/- Module body: lemmas.H3SegmentedF2f3.Adapter -/
section

/-!
# Cached, exactly checked segments for the original H3 decoder

The original configuration, packet, and price-cache wrappers are retained.
Their existing equality lemmas relate this evaluator to the frozen residual
interface. The equality procedures below inspect the actual stored fields.

Original search and certificates retain the credits in PureNumericDefault.
Exact residual interface and this adapter: sess-20261211-2242-f2f3.
-/

namespace H3SegmentedF2f3

open WitegForest H3ResidualF2f3

instance fractionDecidableEq : DecidableEq Fraction := fun a b =>
  if hn : a.num = b.num then
    if hd : a.den = b.den then
      isTrue (by cases a; cases b; cases hn; cases hd; rfl)
    else isFalse (fun h => hd (congrArg Fraction.den h))
  else isFalse (fun h => hn (congrArg Fraction.num h))

instance stateDecidableEq : DecidableEq State := fun a b =>
  if hl : a.lower = b.lower then
    if ht : a.tags = b.tags then
      if hr : a.ratio = b.ratio then
        isTrue (by cases a; cases b; cases hl; cases ht; cases hr; rfl)
      else isFalse (fun h => hr (congrArg State.ratio h))
    else isFalse (fun h => ht (congrArg State.tags h))
  else isFalse (fun h => hl (congrArg State.lower h))

/-- A constructive decision procedure on the full pending work and code. -/
def cursorDecidableEq : DecidableEq Cursor := inferInstance

/-- Preserve exactly the forcing and price caching of the original run. -/
def cachedAdvance (P : Nat → Nat → Bool) (w e : Nat) (mode : Mode)
    (cut fuel : Nat) (pending : List Item) (code : Nat) : Option Cursor :=
  WitegDyadicDirective.forceConfig (makeConfig w e mode) fun c =>
    WitegDyadicDirective.forcePacket (WitegDyadicFast.fastTable w e cut) fun p =>
      WitegPriceCache.withTable (WitegRawTerminals.valueAt c.tailCap p)
        11 (e + 2 - 11) fun price =>
          advance P price c fuel pending code

theorem cachedAdvance_eq (P : Nat → Nat → Bool) (w e : Nat) (mode : Mode)
    (cut fuel : Nat) (pending : List Item) (code : Nat) :
    cachedAdvance P w e mode cut fuel pending code =
      advance P
        (WitegRawTerminals.valueAt (makeConfig w e mode).tailCap
          (WitegDyadicFast.fastTable w e cut))
        (makeConfig w e mode) fuel pending code := by
  simp only [cachedAdvance, WitegDyadicDirective.forceConfig_eq,
    WitegDyadicDirective.forcePacket_eq, WitegPriceCache.withTable_eq]

/-- All fields of the proposed endpoint must agree with the actual result. -/
def checkSegment (P : Nat → Nat → Bool) (w e : Nat) (mode : Mode)
    (cut fuel : Nat) (start finish : Cursor) : Bool :=
  decide (cachedAdvance P w e mode cut fuel start.1 start.2 = some finish)

theorem checkSegment_sound (P : Nat → Nat → Bool) (w e : Nat) (mode : Mode)
    (cut fuel : Nat) (start finish : Cursor)
    (h : checkSegment P w e mode cut fuel start finish = true) :
    advance P
      (WitegRawTerminals.valueAt (makeConfig w e mode).tailCap
        (WitegDyadicFast.fastTable w e cut))
      (makeConfig w e mode) fuel start.1 start.2 = some finish := by
  have checked : cachedAdvance P w e mode cut fuel start.1 start.2 = some finish :=
    of_decide_eq_true h
  rw [cachedAdvance_eq] at checked
  exact checked

theorem checkSegment_preserves_residual (P : Nat → Nat → Bool)
    (w e : Nat) (mode : Mode) (cut fuel : Nat) (start finish : Cursor)
    (h : checkSegment P w e mode cut fuel start finish = true) :
    residual P
      (WitegRawTerminals.valueAt (makeConfig w e mode).tailCap
        (WitegDyadicFast.fastTable w e cut))
      (makeConfig w e mode) start.1 start.2 =
    residual P
      (WitegRawTerminals.valueAt (makeConfig w e mode).tailCap
        (WitegDyadicFast.fastTable w e cut))
      (makeConfig w e mode) finish.1 finish.2 :=
  advance_preserves_residual P _ _ fuel start.1 start.2 finish.1 finish.2
    (checkSegment_sound P w e mode cut fuel start finish h)

end H3SegmentedF2f3

end

/- Module body: lemmas.E1052Session9a73.Frontier -/
section

/-!
# Compact, exactly checked frontiers for the original H3 decoder

A path records an original action opcode and a zero-based child index at
each ancestor. Rebuilding that path retains every right sibling at every
ancestor. Earlier siblings are not asserted solved by the path: an exact
checked segment must establish the complete reconstructed endpoint.

Original action, price, and certificate mathematics retain the authorship in
PureNumericDefault. The residual interface and cached adapter retain f2f3's
authorship. Compact frontier reconstruction: sess-20261214-0600-9a73.
-/

namespace E1052Session9a73

open WitegForest H3ResidualF2f3

/-- Each pair is an original opcode and a zero-based selected child index. -/
abbrev Path := List (Nat × Nat)

/-- Reconstruct the current item and every pending right sibling.
No ancestor action may fail or close, and every selected child must exist. -/
def rebuild (P : Nat → Nat → Bool) (price : Nat → Fraction) (c : Config) :
    Item → Path → Option (List Item)
  | root, [] => some [root]
  | (0, _), _ :: _ => none
  | (_, none), _ :: _ => none
  | (depth + 1, some s), (opcode, index) :: path =>
    WitegStrictPools.forceState s fun state =>
      match WitegPricesRun.action P price c state opcode with
      | .failed => none
      | .done => none
      | .next children =>
        (children[index]?).bind fun child =>
          (rebuild P price c (depth, child) path).map fun pending =>
            pending ++ (children.drop (index + 1)).map (fun x => (depth, x))

/-- `none` denotes the empty frontier; `some []` denotes the initial root. -/
def frontier (P : Nat → Nat → Bool) (price : Nat → Fraction) (c : Config)
    (root : Item) (path : Option Path) : Option (List Item) :=
  match path with
  | none => some []
  | some path => rebuild P price c root path

private theorem selected_child {α : Type} (left : List α) (child : α)
    (right : List α) : (left ++ child :: right)[left.length]? = some child := by
  simp

private theorem right_siblings {α : Type} (left : List α) (child : α)
    (right : List α) : (left ++ child :: right).drop (left.length + 1) = right := by
  simp

/-- Selecting a child preserves exactly its recursively reconstructed work
followed by all original right siblings, in their original order. -/
theorem rebuild_of_child_split (P : Nat → Nat → Bool)
    (price : Nat → Fraction) (c : Config) (depth : Nat) (s : State)
    (opcode : Nat) (left : List (Option State)) (child : Option State)
    (right : List (Option State)) (path : Path)
    (h : WitegPricesRun.action P price c s opcode = .next (left ++ child :: right)) :
    rebuild P price c (depth + 1, some s) ((opcode, left.length) :: path) =
      (rebuild P price c (depth, child) path).map
        (fun pending => pending ++ right.map (fun x => (depth, x))) := by
  simp only [rebuild, WitegStrictPools.forceState_eq, h,
    selected_child, right_siblings, Option.bind_some]

/-- Preserve the original forcing and price-cache wrappers during rebuilding. -/
def cachedFrontier (P : Nat → Nat → Bool) (w e : Nat) (mode : Mode)
    (cut : Nat) (root : Item) (path : Option Path) : Option (List Item) :=
  WitegDyadicDirective.forceConfig (makeConfig w e mode) fun c =>
    WitegDyadicDirective.forcePacket (WitegDyadicFast.fastTable w e cut) fun p =>
      WitegPriceCache.withTable (WitegRawTerminals.valueAt c.tailCap p)
        11 (e + 2 - 11) fun price =>
          frontier P price c root path

theorem cachedFrontier_eq (P : Nat → Nat → Bool) (w e : Nat) (mode : Mode)
    (cut : Nat) (root : Item) (path : Option Path) :
    cachedFrontier P w e mode cut root path =
      frontier P
        (WitegRawTerminals.valueAt (makeConfig w e mode).tailCap
          (WitegDyadicFast.fastTable w e cut))
        (makeConfig w e mode) root path := by
  simp only [cachedFrontier, WitegDyadicDirective.forceConfig_eq,
    WitegDyadicDirective.forcePacket_eq, WitegPriceCache.withTable_eq]

/-- The exact original decoder denotation of a reconstructed frontier. -/
def frontierResidual (P : Nat → Nat → Bool) (price : Nat → Fraction)
    (c : Config) (root : Item) (path : Option Path) (code : Nat) : Option Nat :=
  (frontier P price c root path).bind (fun pending => residual P price c pending code)

theorem frontierResidual_initial (P : Nat → Nat → Bool)
    (price : Nat → Fraction) (c : Config) (root : Item) (code : Nat) :
    frontierResidual P price c root (some []) code =
      residual P price c [root] code := rfl

theorem frontierResidual_terminal (P : Nat → Nat → Bool)
    (price : Nat → Fraction) (c : Config) (root : Item) (code : Nat) :
    frontierResidual P price c root none code = some code := rfl

/-- Invalid paths reject. Valid paths are checked against the entire original
advance result, including every state field, sibling, depth, and remaining code. -/
def checkFrontierSegment (P : Nat → Nat → Bool) (price : Nat → Fraction)
    (c : Config) (fuel : Nat) (root : Item) (startPath : Option Path)
    (startCode : Nat) (finishPath : Option Path) (finishCode : Nat) : Bool :=
  match frontier P price c root startPath with
  | none => false
  | some pending =>
    match frontier P price c root finishPath with
    | none => false
    | some final => decide (advance P price c fuel pending startCode = some (final, finishCode))

/-- Successful checks certify both full frontiers and the exact advance result. -/
theorem checkFrontierSegment_sound (P : Nat → Nat → Bool)
    (price : Nat → Fraction) (c : Config) (fuel : Nat) (root : Item)
    (startPath : Option Path) (startCode : Nat)
    (finishPath : Option Path) (finishCode : Nat)
    (h : checkFrontierSegment P price c fuel root startPath startCode finishPath finishCode = true) :
    ∃ pending final,
      frontier P price c root startPath = some pending ∧
      frontier P price c root finishPath = some final ∧
      advance P price c fuel pending startCode = some (final, finishCode) := by
  unfold checkFrontierSegment at h
  cases hs : frontier P price c root startPath with
  | none =>
    rw [hs] at h
    contradiction
  | some pending =>
    rw [hs] at h
    cases hf : frontier P price c root finishPath with
    | none =>
      rw [hf] at h
      contradiction
    | some final =>
      rw [hf] at h
      have checked : advance P price c fuel pending startCode = some (final, finishCode) :=
        of_decide_eq_true h
      exact ⟨pending, final, rfl, rfl, checked⟩

/-- A successful compact check is an exact equality of original decoder
denotations. A compact path by itself supplies no proof of skipped work. -/
theorem checkFrontierSegment_preserves_residual (P : Nat → Nat → Bool)
    (price : Nat → Fraction) (c : Config) (fuel : Nat) (root : Item)
    (startPath : Option Path) (startCode : Nat)
    (finishPath : Option Path) (finishCode : Nat)
    (h : checkFrontierSegment P price c fuel root startPath startCode finishPath finishCode = true) :
    frontierResidual P price c root startPath startCode =
      frontierResidual P price c root finishPath finishCode := by
  rcases checkFrontierSegment_sound P price c fuel root
    startPath startCode finishPath finishCode h with ⟨pending, final, hs, hf, checked⟩
  simpa only [frontierResidual, hs, hf, Option.bind_some] using
    advance_preserves_residual P price c fuel pending startCode final finishCode checked

/-- One shared original price cache serves both frontier reconstructions and
the original bounded evaluator. -/
def checkCachedFrontierSegment (P : Nat → Nat → Bool) (w e : Nat) (mode : Mode)
    (cut fuel : Nat) (root : Item) (startPath : Option Path) (startCode : Nat)
    (finishPath : Option Path) (finishCode : Nat) : Bool :=
  WitegDyadicDirective.forceConfig (makeConfig w e mode) fun c =>
    WitegDyadicDirective.forcePacket (WitegDyadicFast.fastTable w e cut) fun p =>
      WitegPriceCache.withTable (WitegRawTerminals.valueAt c.tailCap p)
        11 (e + 2 - 11) fun price =>
          checkFrontierSegment P price c fuel root startPath startCode finishPath finishCode

theorem checkCachedFrontierSegment_eq (P : Nat → Nat → Bool)
    (w e : Nat) (mode : Mode) (cut fuel : Nat) (root : Item)
    (startPath : Option Path) (startCode : Nat)
    (finishPath : Option Path) (finishCode : Nat) :
    checkCachedFrontierSegment P w e mode cut fuel root startPath startCode finishPath finishCode =
      checkFrontierSegment P
        (WitegRawTerminals.valueAt (makeConfig w e mode).tailCap
          (WitegDyadicFast.fastTable w e cut))
        (makeConfig w e mode) fuel root startPath startCode finishPath finishCode := by
  simp only [checkCachedFrontierSegment, WitegDyadicDirective.forceConfig_eq,
    WitegDyadicDirective.forcePacket_eq, WitegPriceCache.withTable_eq]

theorem checkCachedFrontierSegment_preserves_residual (P : Nat → Nat → Bool)
    (w e : Nat) (mode : Mode) (cut fuel : Nat) (root : Item)
    (startPath : Option Path) (startCode : Nat)
    (finishPath : Option Path) (finishCode : Nat)
    (h : checkCachedFrontierSegment P w e mode cut fuel root
      startPath startCode finishPath finishCode = true) :
    frontierResidual P
        (WitegRawTerminals.valueAt (makeConfig w e mode).tailCap
          (WitegDyadicFast.fastTable w e cut))
        (makeConfig w e mode) root startPath startCode =
      frontierResidual P
        (WitegRawTerminals.valueAt (makeConfig w e mode).tailCap
          (WitegDyadicFast.fastTable w e cut))
        (makeConfig w e mode) root finishPath finishCode := by
  rw [checkCachedFrontierSegment_eq] at h
  exact checkFrontierSegment_preserves_residual P _ _ fuel root
    startPath startCode finishPath finishCode h

end E1052Session9a73

end

/- Module body: PackedPathB3e8 -/
section

/-!
# Natural-number encoding of opcode-one frontier paths

The leading hexadecimal digit 1 is the terminal sentinel. Low digits are
decoded first, so zero child indices retain their exact positions. Zero encodes
the absent frontier, while 1 encodes the present empty path.

Integration encoding: sess-20261214-0606-b3e8. The original path semantics and
frontier reconstruction retain sess-20261214-0600-9a73's authorship.
-/

namespace E1052SessionB3e8.PackedPath

def decode (n : Nat) : Option (List (Nat × Nat)) :=
  if h : 16 ≤ n then
    (decode (n / 16)).map ((1, n % 16) :: ·)
  else if n = 1 then some [] else none
termination_by n
decreasing_by
  exact Nat.div_lt_self (Nat.lt_of_lt_of_le (by decide) h) (by decide)

end E1052SessionB3e8.PackedPath

end

/- Module body: lemmas.E1052SessionB3e8.Row841Compact.Defs -/
section

/-! Compact exact frontier proof for the already-proved original Row841.
Representation/assembly: sess-20261214-0606-b3e8. Frontier reconstruction and
original row proof: sess-20261214-0600-9a73. Original mathematics, certificate,
residual composition and adapter retain all credits in the unchanged imports.
Every original action, child, right sibling, depth and code remains checked. -/
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000

namespace E1052SessionB3e8.Row841Compact
open E1052Session9a73 H3ResidualF2f3

def cell : Nat := 0x7ff7ff7ff6beafffbffefed6ebd7a00fd7468fd4dfaec758ddeb0006ba8eeaf407f680df6ba03d7d5d7b5f47adf7dbef57fdac060ffad46dd5ed07a09b136ef5d5bea30103b5bab83a37d7dad6dd0075a0e8f7defb7efb7df77fffd5a36fbebaffadda0038e83f5d77abbf7feaedbd5daf401dadd07efd47efd5d400775b6eededfdf7ddfebfa80fabbdf7aeaf58000000e80003a0eb6bffedd5da3fed1b67bf63dfbf7bfef4f7efdeffbaffbfead7fbfd5d4076b741fbf51fbf575000007571efa3dfb7ffdfff7c75fdff77fdbffefc75fdff77fdbffefdff7bfd7ffd501f577bef5d5ffff5bfffeb63f5df7dfbfdfef5ffff51d7bb5e9d75befbdb7ef5ffff576eedebfbdfdb40001fbea0ea0eb68edbaf836d1dbaf8375bbbfa8e83bb6f50001df5007eb75d40075b41d06dbfabb76c75dbb76c0075b4636f576ed8ebb76ed831db6bfaeaebaef1bdf77d4000768fb5c0603d077abd737b5d63ed7bb7dfdeffffbfeffbfbfffefbfefeff7fffdff7fffdf57fdff6bd576babbfbebfec77b5ff5680e3bfd5ddfeaf6f41ffab53c7eaeef7aba0dd6eeaeeebd5b5dda00c75daf7fd5adf5fdfd1eef57f5fd6ffabfeaffefefffbfafbb77fb740001ebd6d1f57404eb47ebd6d1f575efbfd6fadf7a37f6bf5776bfb5001d76fbefabafab7ebfeffbfed5b63b4075b46d3ddef47d7d5bb5d776bdebbdaf7f7bdff6000c6bd8f6edb537b5b4007bd41d7f50103d1f5d1efbfbd7fdbb7dead004fdfb5efab41f1bf7abfffeaebffefefffb1bdef577affefeb7a3fd1803b1babfebf6edbeb5f51c76b7f7fb7f6dd7af6fefa3feadeb7f7dff6ffbd5a03e83eb5f7df6faeac1f7ea37ab7df6f7d5baf56fbaffaad000380307abaeb7b1f6aeeddeadd6fad07afb58ed63b5dbeb7ddf407a3adb5b5df7aeaeafbfffdbd5f6d39
def cut : Nat := 2 ^ (cell % 128)
def initialCode : Nat := WitegNumericInstructions.expand (cell >>> 7)
def codeAt (n : Nat) : Nat := initialCode / 9 ^ n
def root : H3ResidualF2f3.Item :=
  (55, some ⟨2048, [31, 223, 607], WitegForest.Fraction.one⟩)

def R (path : Option E1052Session9a73.Path) (code : Nat) : Option Nat :=
  E1052Session9a73.frontierResidual WitegSingleExceptions.filter
    (WitegRawTerminals.valueAt (WitegForest.makeConfig 10321 53 .sixHoles).tailCap
      (WitegDyadicFast.fastTable 10321 53 cut))
    (WitegForest.makeConfig 10321 53 .sixHoles) root path code

def pathData : List Nat := [
  1, 0x1d13001, 0x1002101011, 0x121201011, 0x11101231201011, 0x10011102011,
  0x1021102011, 0x19031102011, 0x1030101302011, 0x1040101302011, 0x112302011, 0x101022302011,
  0x163001021, 0x130163101021, 0x12161201021, 0x10322201021, 0x11010160132201021, 0x110030160132201021,
  0x104201021, 0x1100b114201021, 0x13224201021, 0x19002034201021, 0x110134201021, 0x1234201021,
  0x10031010234201021, 0x104131010234201021, 0x130045201021, 0x1111050110301021, 0x111401021, 0x12033401021,
  0x111163401021, 0x131501021, 0x111122501021, 0x10111122501021, 0x1020212122501021, 0x11010601021,
  0x1120601021, 0x12220601021, 0x103320601021, 0x12011021601021, 0x102202021, 0x11232202021,
  0x1200b332202021, 0x1130033202021, 0x11014053202021, 0x15053202021, 0x100505053202021, 0x1150063202021,
  0x17001051063202021, 0x1021302021, 0x1700102302021, 0x121502021, 0x1310101171502021, 0x1a400201171502021,
  0x1700201171502021, 0x12c00201171502021, 0x117d00201171502021, 0x133f00201171502021, 0x1250301171502021, 0x110f0301171502021,
  0x1b2301171502021, 0x11021171502021, 0x121021171502021, 0x111152021171502021, 0x1372021171502021, 0x10254021171502021,
  0x111074021171502021, 0x1036021171502021, 0x112171502021, 0x12024171502021, 0x11044024171502021, 0x120036024171502021,
  0x1320602021, 0x14004130602021, 0x109014130602021, 0x10e014130602021, 0x13015130602021, 0x1f015130602021,
  0x1f011230602021, 0x103010330602021, 0x1700041330602021, 0x14310041330602021, 0x132510041330602021, 0x185610041330602021,
  0x143810041330602021, 0x165910041330602021, 0x112b10041330602021, 0x1210102330602021, 0x1502330602021, 0x1000101103330602021,
  0x11301101103330602021, 0x173501101103330602021, 0x113701101103330602021, 0x1000113330602021, 0x141113330602021, 0x121602021,
  0x14121602021, 0x103104121602021, 0x11225104121602021, 0x130020221602021, 0x10141602021, 0x1190011141602021,
  0x110212141602021, 0x11302602021, 0x1a00102402602021, 0x1510102402602021, 0x100104402602021, 0x1011101120502602021,
  0x10150502602021, 0x1021011060502602021, 0x1021130411060502602021, 0x161012060502602021, 0x13310160502602021, 0x170502602021,
  0x10412021, 0x1101121, 0x1031222121, 0x10304121, 0x1b20111304121, 0x1710121304121,
  0
]
def path (i : Nat) : Option E1052Session9a73.Path :=
  E1052SessionB3e8.PackedPath.decode (pathData.getD i 0)
def steps (i : Nat) : Nat := min (32 * i) 3837
def fuel (i : Nat) : Nat := steps (i + 1) - steps i
def check (i : Nat) : Bool :=
  checkCachedFrontierSegment WitegSingleExceptions.filter 10321 53 .sixHoles cut
    (fuel i) root (path i) (codeAt (steps i))
    (path (i + 1)) (codeAt (steps (i + 1)))
def Claims (first : Nat) : Nat → Prop
  | 0 => True
  | count + 1 => check first = true ∧ Claims (first + 1) count

theorem claims_preserve_frontier (first count : Nat) (h : Claims first count) :
    R (path first) (codeAt (steps first)) =
      R (path (first + count)) (codeAt (steps (first + count))) := by
  induction count generalizing first with
  | zero => rfl
  | succ count ih =>
    have step := checkCachedFrontierSegment_preserves_residual
      WitegSingleExceptions.filter 10321 53 .sixHoles cut (fuel first) root
      (path first) (codeAt (steps first))
      (path (first + 1)) (codeAt (steps (first + 1))) h.1
    exact step.trans (by
      simpa only [R, Nat.add_assoc, Nat.add_comm 1 count] using ih (first + 1) h.2)

#print axioms claims_preserve_frontier
end E1052SessionB3e8.Row841Compact

end

/- Module body: lemmas.E1052SessionB3e8.Row841Compact.Block00 -/
section

/-! Compact exact frontier proof for the already-proved original Row841.
Representation/assembly: sess-20261214-0606-b3e8. Frontier reconstruction and
original row proof: sess-20261214-0600-9a73. Original mathematics, certificate,
residual composition and adapter retain all credits in the unchanged imports.
Every original action, child, right sibling, depth and code remains checked. -/
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000

namespace E1052SessionB3e8.Row841Compact
theorem block00 : Claims 0 8 := by
  repeat' apply And.intro
  all_goals first | exact True.intro | decide +kernel

#print axioms block00
end E1052SessionB3e8.Row841Compact

end

/- Module body: lemmas.E1052SessionB3e8.Row841Compact.Block01 -/
section

/-! Compact exact frontier proof for the already-proved original Row841.
Representation/assembly: sess-20261214-0606-b3e8. Frontier reconstruction and
original row proof: sess-20261214-0600-9a73. Original mathematics, certificate,
residual composition and adapter retain all credits in the unchanged imports.
Every original action, child, right sibling, depth and code remains checked. -/
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000

namespace E1052SessionB3e8.Row841Compact
theorem block01 : Claims 8 8 := by
  repeat' apply And.intro
  all_goals first | exact True.intro | decide +kernel

#print axioms block01
end E1052SessionB3e8.Row841Compact

end

/- Module body: lemmas.E1052SessionB3e8.Row841Compact.Block02 -/
section

/-! Compact exact frontier proof for the already-proved original Row841.
Representation/assembly: sess-20261214-0606-b3e8. Frontier reconstruction and
original row proof: sess-20261214-0600-9a73. Original mathematics, certificate,
residual composition and adapter retain all credits in the unchanged imports.
Every original action, child, right sibling, depth and code remains checked. -/
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000

namespace E1052SessionB3e8.Row841Compact
theorem block02 : Claims 16 8 := by
  repeat' apply And.intro
  all_goals first | exact True.intro | decide +kernel

#print axioms block02
end E1052SessionB3e8.Row841Compact

end

/- Module body: lemmas.E1052SessionB3e8.Row841Compact.Block03 -/
section

/-! Compact exact frontier proof for the already-proved original Row841.
Representation/assembly: sess-20261214-0606-b3e8. Frontier reconstruction and
original row proof: sess-20261214-0600-9a73. Original mathematics, certificate,
residual composition and adapter retain all credits in the unchanged imports.
Every original action, child, right sibling, depth and code remains checked. -/
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000

namespace E1052SessionB3e8.Row841Compact
theorem block03 : Claims 24 8 := by
  repeat' apply And.intro
  all_goals first | exact True.intro | decide +kernel

#print axioms block03
end E1052SessionB3e8.Row841Compact

end

/- Module body: lemmas.E1052SessionB3e8.Row841Compact.Block04 -/
section

/-! Compact exact frontier proof for the already-proved original Row841.
Representation/assembly: sess-20261214-0606-b3e8. Frontier reconstruction and
original row proof: sess-20261214-0600-9a73. Original mathematics, certificate,
residual composition and adapter retain all credits in the unchanged imports.
Every original action, child, right sibling, depth and code remains checked. -/
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000

namespace E1052SessionB3e8.Row841Compact
theorem block04 : Claims 32 8 := by
  repeat' apply And.intro
  all_goals first | exact True.intro | decide +kernel

#print axioms block04
end E1052SessionB3e8.Row841Compact

end

/- Module body: lemmas.E1052SessionB3e8.Row841Compact.Block05 -/
section

/-! Compact exact frontier proof for the already-proved original Row841.
Representation/assembly: sess-20261214-0606-b3e8. Frontier reconstruction and
original row proof: sess-20261214-0600-9a73. Original mathematics, certificate,
residual composition and adapter retain all credits in the unchanged imports.
Every original action, child, right sibling, depth and code remains checked. -/
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000

namespace E1052SessionB3e8.Row841Compact
theorem block05 : Claims 40 8 := by
  repeat' apply And.intro
  all_goals first | exact True.intro | decide +kernel

#print axioms block05
end E1052SessionB3e8.Row841Compact

end

/- Module body: lemmas.E1052SessionB3e8.Row841Compact.Block06 -/
section

/-! Compact exact frontier proof for the already-proved original Row841.
Representation/assembly: sess-20261214-0606-b3e8. Frontier reconstruction and
original row proof: sess-20261214-0600-9a73. Original mathematics, certificate,
residual composition and adapter retain all credits in the unchanged imports.
Every original action, child, right sibling, depth and code remains checked. -/
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000

namespace E1052SessionB3e8.Row841Compact
theorem block06 : Claims 48 8 := by
  repeat' apply And.intro
  all_goals first | exact True.intro | decide +kernel

#print axioms block06
end E1052SessionB3e8.Row841Compact

end

/- Module body: lemmas.E1052SessionB3e8.Row841Compact.Block07 -/
section

/-! Compact exact frontier proof for the already-proved original Row841.
Representation/assembly: sess-20261214-0606-b3e8. Frontier reconstruction and
original row proof: sess-20261214-0600-9a73. Original mathematics, certificate,
residual composition and adapter retain all credits in the unchanged imports.
Every original action, child, right sibling, depth and code remains checked. -/
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000

namespace E1052SessionB3e8.Row841Compact
theorem block07 : Claims 56 8 := by
  repeat' apply And.intro
  all_goals first | exact True.intro | decide +kernel

#print axioms block07
end E1052SessionB3e8.Row841Compact

end

/- Module body: lemmas.E1052SessionB3e8.Row841Compact.Block08 -/
section

/-! Compact exact frontier proof for the already-proved original Row841.
Representation/assembly: sess-20261214-0606-b3e8. Frontier reconstruction and
original row proof: sess-20261214-0600-9a73. Original mathematics, certificate,
residual composition and adapter retain all credits in the unchanged imports.
Every original action, child, right sibling, depth and code remains checked. -/
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000

namespace E1052SessionB3e8.Row841Compact
theorem block08 : Claims 64 8 := by
  repeat' apply And.intro
  all_goals first | exact True.intro | decide +kernel

#print axioms block08
end E1052SessionB3e8.Row841Compact

end

/- Module body: lemmas.E1052SessionB3e8.Row841Compact.Block09 -/
section

/-! Compact exact frontier proof for the already-proved original Row841.
Representation/assembly: sess-20261214-0606-b3e8. Frontier reconstruction and
original row proof: sess-20261214-0600-9a73. Original mathematics, certificate,
residual composition and adapter retain all credits in the unchanged imports.
Every original action, child, right sibling, depth and code remains checked. -/
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000

namespace E1052SessionB3e8.Row841Compact
theorem block09 : Claims 72 8 := by
  repeat' apply And.intro
  all_goals first | exact True.intro | decide +kernel

#print axioms block09
end E1052SessionB3e8.Row841Compact

end

/- Module body: lemmas.E1052SessionB3e8.Row841Compact.Block10 -/
section

/-! Compact exact frontier proof for the already-proved original Row841.
Representation/assembly: sess-20261214-0606-b3e8. Frontier reconstruction and
original row proof: sess-20261214-0600-9a73. Original mathematics, certificate,
residual composition and adapter retain all credits in the unchanged imports.
Every original action, child, right sibling, depth and code remains checked. -/
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000

namespace E1052SessionB3e8.Row841Compact
theorem block10 : Claims 80 8 := by
  repeat' apply And.intro
  all_goals first | exact True.intro | decide +kernel

#print axioms block10
end E1052SessionB3e8.Row841Compact

end

/- Module body: lemmas.E1052SessionB3e8.Row841Compact.Block11 -/
section

/-! Compact exact frontier proof for the already-proved original Row841.
Representation/assembly: sess-20261214-0606-b3e8. Frontier reconstruction and
original row proof: sess-20261214-0600-9a73. Original mathematics, certificate,
residual composition and adapter retain all credits in the unchanged imports.
Every original action, child, right sibling, depth and code remains checked. -/
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000

namespace E1052SessionB3e8.Row841Compact
theorem block11 : Claims 88 8 := by
  repeat' apply And.intro
  all_goals first | exact True.intro | decide +kernel

#print axioms block11
end E1052SessionB3e8.Row841Compact

end

/- Module body: lemmas.E1052SessionB3e8.Row841Compact.Block12 -/
section

/-! Compact exact frontier proof for the already-proved original Row841.
Representation/assembly: sess-20261214-0606-b3e8. Frontier reconstruction and
original row proof: sess-20261214-0600-9a73. Original mathematics, certificate,
residual composition and adapter retain all credits in the unchanged imports.
Every original action, child, right sibling, depth and code remains checked. -/
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000

namespace E1052SessionB3e8.Row841Compact
theorem block12 : Claims 96 8 := by
  repeat' apply And.intro
  all_goals first | exact True.intro | decide +kernel

#print axioms block12
end E1052SessionB3e8.Row841Compact

end

/- Module body: lemmas.E1052SessionB3e8.Row841Compact.Block13 -/
section

/-! Compact exact frontier proof for the already-proved original Row841.
Representation/assembly: sess-20261214-0606-b3e8. Frontier reconstruction and
original row proof: sess-20261214-0600-9a73. Original mathematics, certificate,
residual composition and adapter retain all credits in the unchanged imports.
Every original action, child, right sibling, depth and code remains checked. -/
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000

namespace E1052SessionB3e8.Row841Compact
theorem block13 : Claims 104 8 := by
  repeat' apply And.intro
  all_goals first | exact True.intro | decide +kernel

#print axioms block13
end E1052SessionB3e8.Row841Compact

end

/- Module body: lemmas.E1052SessionB3e8.Row841Compact.Block14 -/
section

/-! Compact exact frontier proof for the already-proved original Row841.
Representation/assembly: sess-20261214-0606-b3e8. Frontier reconstruction and
original row proof: sess-20261214-0600-9a73. Original mathematics, certificate,
residual composition and adapter retain all credits in the unchanged imports.
Every original action, child, right sibling, depth and code remains checked. -/
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000

namespace E1052SessionB3e8.Row841Compact
theorem block14 : Claims 112 8 := by
  repeat' apply And.intro
  all_goals first | exact True.intro | decide +kernel

#print axioms block14
end E1052SessionB3e8.Row841Compact

end

/- Module body: lemmas.E1052SessionB3e8.Row841Compact.Final -/
section

/-! Compact exact frontier proof for the already-proved original Row841.
Representation/assembly: sess-20261214-0606-b3e8. Frontier reconstruction and
original row proof: sess-20261214-0600-9a73. Original mathematics, certificate,
residual composition and adapter retain all credits in the unchanged imports.
Every original action, child, right sibling, depth and code remains checked. -/
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000

namespace E1052SessionB3e8.Row841Compact
open E1052Session9a73 WitegForest WitegNumericInstructions WitegRejectedCover H3ResidualF2f3

private theorem finish_frontier (P : Nat → Nat → Bool)
    (price : Nat → Fraction) (c : Config) (root : Item)
    (start finish : Option Path) (initial startCode finishCode : Nat)
    (hs : start = some []) (hf : finish = none)
    (hc : startCode = initial) (hz : finishCode = 0)
    (h : frontierResidual P price c root start startCode =
      frontierResidual P price c root finish finishCode) :
    residual P price c [root] initial = some 0 := by
  subst start
  subst finish
  subst startCode
  subst finishCode
  exact (frontierResidual_initial P price c root initial).symm.trans
    (h.trans (frontierResidual_terminal P price c root 0))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : sixHoleRows[32]? = some 10321 ∧
    sixHolesCells[32]? = some cell := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem configuration_valid : (makeConfig 10321 53 .sixHoles).valid = true := by
  decide +kernel

theorem base_positive : 0 < (10321 : Nat) := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem cutoff_gt_four : 4 < cut := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem denominator_positive : 0 < (makeConfig 10321 53 .sixHoles).tailCap.den := by
  decide +kernel

theorem initial_code : codeAt 0 = initialCode := by
  simp only [codeAt, Nat.pow_zero, Nat.div_one]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem terminal_code : codeAt 3837 = 0 := by decide +kernel

theorem complete_frontier : R (path 0) (codeAt (steps 0)) =
    R (path 120) (codeAt (steps 120)) := by
  calc
    R (path 0) (codeAt (steps 0)) = R (path 8) (codeAt (steps 8)) :=
      claims_preserve_frontier 0 8 block00
    _ = R (path 16) (codeAt (steps 16)) :=
      claims_preserve_frontier 8 8 block01
    _ = R (path 24) (codeAt (steps 24)) :=
      claims_preserve_frontier 16 8 block02
    _ = R (path 32) (codeAt (steps 32)) :=
      claims_preserve_frontier 24 8 block03
    _ = R (path 40) (codeAt (steps 40)) :=
      claims_preserve_frontier 32 8 block04
    _ = R (path 48) (codeAt (steps 48)) :=
      claims_preserve_frontier 40 8 block05
    _ = R (path 56) (codeAt (steps 56)) :=
      claims_preserve_frontier 48 8 block06
    _ = R (path 64) (codeAt (steps 64)) :=
      claims_preserve_frontier 56 8 block07
    _ = R (path 72) (codeAt (steps 72)) :=
      claims_preserve_frontier 64 8 block08
    _ = R (path 80) (codeAt (steps 80)) :=
      claims_preserve_frontier 72 8 block09
    _ = R (path 88) (codeAt (steps 88)) :=
      claims_preserve_frontier 80 8 block10
    _ = R (path 96) (codeAt (steps 96)) :=
      claims_preserve_frontier 88 8 block11
    _ = R (path 104) (codeAt (steps 104)) :=
      claims_preserve_frontier 96 8 block12
    _ = R (path 112) (codeAt (steps 112)) :=
      claims_preserve_frontier 104 8 block13
    _ = R (path 120) (codeAt (steps 120)) :=
      claims_preserve_frontier 112 8 block14

theorem residual_closed :
    residual WitegSingleExceptions.filter
      (WitegRawTerminals.valueAt (makeConfig 10321 53 .sixHoles).tailCap
        (WitegDyadicFast.fastTable 10321 53 cut))
      (makeConfig 10321 53 .sixHoles) [root] initialCode = some 0 :=
  finish_frontier WitegSingleExceptions.filter
    (WitegRawTerminals.valueAt (makeConfig 10321 53 .sixHoles).tailCap
      (WitegDyadicFast.fastTable 10321 53 cut))
    (makeConfig 10321 53 .sixHoles) root (path 0) (path 120) initialCode
    (codeAt 0) (codeAt 3837) (by decide +kernel) (by decide +kernel) initial_code terminal_code complete_frontier

/-- The unchanged original packed Boolean test, proved from exact segments. -/
theorem accepted : test .sixHoles 10321 cell = true := by
  have result := residual_closed
  unfold cut root initialCode at result
  exact test_of_residual .sixHoles 10321 cell configuration_valid base_positive
    cutoff_gt_four denominator_positive result

/-- The original search tree has no unresolved node. -/
theorem closed : (searchMode 10321 53 .sixHoles).unresolved = 0 :=
  single .sixHoles 10321 cell accepted

#print axioms position
#print axioms configuration_valid
#print axioms base_positive
#print axioms cutoff_gt_four
#print axioms denominator_positive
#print axioms initial_code
#print axioms terminal_code
#print axioms complete_frontier
#print axioms residual_closed
#print axioms accepted
#print axioms closed
end E1052SessionB3e8.Row841Compact

end

/- Module body: RegionBridgeB3e8 -/
section

/-!
# Regional bridge for the exact registered Erdős 1052 H3 assertion

Session sess-20261214-0606-b3e8. Research module only.
The imported prefix retains the original Witeg, ced9, d425, 324f and f2f3 credits.
This file generalizes the already checked registered bridge by supplying only
closures for the current value of w in a specified region. Every original
mathematical premise and every component of the registered conclusion is
transcribed unchanged. No canonical declaration is redefined.

Source-only draft: compilation and independent kernel replay are pending.
This is not an upstream reduction, a complete H3 proof, or a stock verdict.
-/

namespace E1052SessionB3e8.RegionBridge

open WitegForest WitegGenuineDispatch WitegDispatchElimination

/-- The original rejected-search obligation restricted to a predicate on w. -/
def RejectedSearchesIn (region : Nat → Prop) : Prop :=
  ∀ w : Nat, region w → 2626 ≤ w → w ≤ 24989 → w.Prime → w % 4 = 1 →
    WitegMaskTables.kept w = false →
    ∃ e : Nat, e ≤ 53 ∧
      ((searchMode w e .ordinary).unresolved = 0 ∨
       (searchMode w e .sixHoles).unresolved = 0)

/-- At one w, the original cover needs only the two membership-conditional closures. -/
theorem rejected_search_at_of_local_rows {w : Nat}
    (lo : 2626 ≤ w) (res : w % 4 = 1)
    (rej : WitegMaskTables.kept w = false)
    (ordinaryAt : w ∈ WitegRejectedCover.ordinaryRows →
      (searchMode w 53 .ordinary).unresolved = 0)
    (holesAt : w ∈ WitegRejectedCover.sixHoleRows →
      (searchMode w 53 .sixHoles).unresolved = 0) :
    ∃ e : Nat, e ≤ 53 ∧
      ((searchMode w e .ordinary).unresolved = 0 ∨
       (searchMode w e .sixHoles).unresolved = 0) := by
  refine ⟨53, Nat.le_refl _, ?_⟩
  rcases WitegRejectedCover.covers lo res rej with ho | hh
  · exact Or.inl (ordinaryAt ho)
  · exact Or.inr (holesAt hh)

/-- Assemble the regional rejection premise without requesting rows outside region. -/
theorem rejected_searches_in_of_local_rows {region : Nat → Prop}
    (ordinaryAt : ∀ w, region w → w ∈ WitegRejectedCover.ordinaryRows →
      (searchMode w 53 .ordinary).unresolved = 0)
    (holesAt : ∀ w, region w → w ∈ WitegRejectedCover.sixHoleRows →
      (searchMode w 53 .sixHoles).unresolved = 0) :
    RejectedSearchesIn region := by
  intro w hw lo _hi _prime res rej
  exact rejected_search_at_of_local_rows lo res rej
    (ordinaryAt w hw) (holesAt w hw)

/-- The exact inline canonical H3 assertion, with region w as one additional premise. -/
theorem registered_in_of_rejected_searches (region : Nat → Prop)
    (closed : RejectedSearchesIn region) :
    ∀ n w z s : ℕ, region w → (Erdos1052.IsUnitaryPerfect n ∧
    (∀ q,q.Prime ∧ q≠2 ∧ q^2∣n ↔ q=w ∨ q=z) ∧
    2100≤w ∧ w≤24989 ∧ 54525953≤z ∧
    (∀ q∈([3,5,7,19,31,223,607] : List ℕ),q∣n) ∧
    (∀ q,q.Prime → q∣n → q<2100 → q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 ∨ q=223 ∨ q=607)) →
    2626≤w → 2^53≤z → z%3=2 → 128≤padicValNat 2 n → 32∣n.factorization w →
    1≤ s → 2^(s+1)∣w-1 → Nat.testBit 41052635689485834813971285855901189572338478006321352080933449704945434978069522636355609905368100562036191471001453253100706221379242085802983987080689543369098284324750464725765652269848353584891745007563673530422903720067220211671925723380881913117354216816927164818680950060727273027762785493662014245184228543245738413903755429886336282238629731702032 ((List.range w).countP (fun q => decide (2626≤q ∧ q%4=1 ∧ q.Prime)))=true ∧ s≤9 ∧ (8≤ s → w∈([7681,11777,13313,15361] : List ℕ)) ∧ (9≤ s → w=13313 ∨ w=15361) := by
  intro n w z s hw inputs lo large residue binary multiple height divisor
  obtain ⟨unit,rep,wlo,whi,zlo,forced,small⟩ := inputs
  obtain ⟨wp,_,w2⟩ := (rep w).mpr (Or.inl rfl)
  cases keptEq : WitegMaskTables.kept w with
  | true =>
    exact WitegSurvivorHeight.registered_survivor lo whi wp height divisor keptEq
  | false =>
    exfalso
    obtain ⟨e,he,search⟩ := closed w hw lo whi wp
      (WitegBoundedPrimeRank.residue_of_height (by omega) height divisor) keptEq
    have floor : 2^e ≤ z := (Nat.pow_le_pow_right (by decide : 0 < 2) he).trans large
    have hn : n≠0 := unit.2.ne'
    obtain ⟨zp,_,z2⟩ := (rep z).mpr (Or.inr rfl)
    have powerw : 2≤n.factorization w := (wp.pow_dvd_iff_le_factorization hn).mp w2
    have exponentW : 32≤n.factorization w := Nat.le_of_dvd (by omega) multiple
    have exponentZ : 2≤n.factorization z := (zp.pow_dvd_iff_le_factorization hn).mp z2
    have exponent2 : 128≤n.factorization 2 := by rwa [Nat.factorization_def n Nat.prime_two]
    let stripped := fun p => OrdinaryProduct.strip w z (p+1)
    have root (mode : Mode) :
        ∃ ps, Live (makeConfig w e mode) z
          ((2^n.factorization 2+1)*(w^n.factorization w+1)*(z^n.factorization z+1))
          (2^n.factorization 2*w^n.factorization w*z^n.factorization z) stripped rootState ps :=
      ⟨WitegRegisteredStart.pending n w z,
        WitegRegisteredLive.initial (makeConfig w e mode) rfl unit rep wlo whi zlo forced small binary⟩
    rcases search with ordinary | holes
    · exact WitegDispatchElimination.ordinary (stripped:=stripped) ordinary floor
        exponent2 exponentW exponentZ (root .ordinary)
    · exact WitegDispatchElimination.sixHoles (stripped:=stripped) holes floor residue
        exponent2 exponentW exponentZ (root .sixHoles)

/-- The exact regional mathematical statement follows from closures at each current w. -/
theorem registered_in_of_local_rows (region : Nat → Prop)
    (ordinaryAt : ∀ w, region w → w ∈ WitegRejectedCover.ordinaryRows →
      (searchMode w 53 .ordinary).unresolved = 0)
    (holesAt : ∀ w, region w → w ∈ WitegRejectedCover.sixHoleRows →
      (searchMode w 53 .sixHoles).unresolved = 0) :
    ∀ n w z s : ℕ, region w → (Erdos1052.IsUnitaryPerfect n ∧
    (∀ q,q.Prime ∧ q≠2 ∧ q^2∣n ↔ q=w ∨ q=z) ∧
    2100≤w ∧ w≤24989 ∧ 54525953≤z ∧
    (∀ q∈([3,5,7,19,31,223,607] : List ℕ),q∣n) ∧
    (∀ q,q.Prime → q∣n → q<2100 → q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 ∨ q=223 ∨ q=607)) →
    2626≤w → 2^53≤z → z%3=2 → 128≤padicValNat 2 n → 32∣n.factorization w →
    1≤ s → 2^(s+1)∣w-1 → Nat.testBit 41052635689485834813971285855901189572338478006321352080933449704945434978069522636355609905368100562036191471001453253100706221379242085802983987080689543369098284324750464725765652269848353584891745007563673530422903720067220211671925723380881913117354216816927164818680950060727273027762785493662014245184228543245738413903755429886336282238629731702032 ((List.range w).countP (fun q => decide (2626≤q ∧ q%4=1 ∧ q.Prime)))=true ∧ s≤9 ∧ (8≤ s → w∈([7681,11777,13313,15361] : List ℕ)) ∧ (9≤ s → w=13313 ∨ w=15361) :=
  registered_in_of_rejected_searches region
    (rejected_searches_in_of_local_rows ordinaryAt holesAt)

end E1052SessionB3e8.RegionBridge

end

/- Module body: FilteredRowsB3e8 -/
section

/-!
# Finite filtered-row closure for exact regional H3 assembly

Session sess-20261214-0606-b3e8. The original search and numeric certificate
mathematics retain the authorship recorded in PureNumericDefault. This helper
only transports explicitly supplied row closures through exact list membership.
-/

set_option autoImplicit false
set_option maxRecDepth 100000
namespace E1052SessionB3e8.FilteredRows
open WitegForest

def AllClosed (mode : Mode) : List Nat → Prop
  | [] => True
  | w :: rows => (searchMode w 53 mode).unresolved = 0 ∧ AllClosed mode rows

theorem allClosed_each (mode : Mode) (rows : List Nat) :
    AllClosed mode rows → ∀ w, w ∈ rows →
      (searchMode w 53 mode).unresolved = 0 := by
  induction rows with
  | nil =>
    intro _ w hm
    cases hm
  | cons a rows ih =>
    intro h w hm
    rcases List.mem_cons.mp hm with heq | hmem
    · subst w
      exact h.1
    · exact ih h.2 w hmem

theorem closed_in_of_filter (region : Nat → Prop) [DecidablePred region]
    (mode : Mode) (rows : List Nat)
    (h : AllClosed mode (rows.filter fun w => decide (region w))) :
    ∀ w, region w → w ∈ rows → (searchMode w 53 mode).unresolved = 0 := by
  intro w hw hm
  apply allClosed_each mode _ h w
  apply List.mem_filter.mpr
  exact ⟨hm, by simpa only [decide_eq_true_eq] using hw⟩

theorem ordinary_filter_10321 :
    WitegRejectedCover.ordinaryRows.filter (fun w => decide (w = 10321)) = [] := by
  decide +kernel

theorem holes_filter_10321 :
    WitegRejectedCover.sixHoleRows.filter (fun w => decide (w = 10321)) = [10321] := by
  decide +kernel

theorem ordinary_at_10321 :
    ∀ w, w = 10321 → w ∈ WitegRejectedCover.ordinaryRows →
      (searchMode w 53 .ordinary).unresolved = 0 := by
  apply closed_in_of_filter (fun w => w = 10321) .ordinary
  rw [ordinary_filter_10321]
  exact True.intro

theorem holes_at_10321
    (closed : (searchMode 10321 53 .sixHoles).unresolved = 0) :
    ∀ w, w = 10321 → w ∈ WitegRejectedCover.sixHoleRows →
      (searchMode w 53 .sixHoles).unresolved = 0 := by
  apply closed_in_of_filter (fun w => w = 10321) .sixHoles
  rw [holes_filter_10321]
  exact ⟨closed, True.intro⟩

#print axioms allClosed_each
#print axioms closed_in_of_filter
#print axioms ordinary_filter_10321
#print axioms holes_filter_10321
#print axioms ordinary_at_10321
#print axioms holes_at_10321
end E1052SessionB3e8.FilteredRows

end

section
namespace E1052SessionB3e8.Region10321

/-- The original canonical assertion for the explicitly restricted value of w. -/
theorem registered :
    ∀ n w z s : ℕ, w = 10321 → (Erdos1052.IsUnitaryPerfect n ∧
    (∀ q,q.Prime ∧ q≠2 ∧ q^2∣n ↔ q=w ∨ q=z) ∧
    2100≤w ∧ w≤24989 ∧ 54525953≤z ∧
    (∀ q∈([3,5,7,19,31,223,607] : List ℕ),q∣n) ∧
    (∀ q,q.Prime → q∣n → q<2100 → q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 ∨ q=223 ∨ q=607)) →
    2626≤w → 2^53≤z → z%3=2 → 128≤padicValNat 2 n → 32∣n.factorization w →
    1≤ s → 2^(s+1)∣w-1 → Nat.testBit 41052635689485834813971285855901189572338478006321352080933449704945434978069522636355609905368100562036191471001453253100706221379242085802983987080689543369098284324750464725765652269848353584891745007563673530422903720067220211671925723380881913117354216816927164818680950060727273027762785493662014245184228543245738413903755429886336282238629731702032 ((List.range w).countP (fun q => decide (2626≤q ∧ q%4=1 ∧ q.Prime)))=true ∧ s≤9 ∧ (8≤ s → w∈([7681,11777,13313,15361] : List ℕ)) ∧ (9≤ s → w=13313 ∨ w=15361) :=
  E1052SessionB3e8.RegionBridge.registered_in_of_local_rows
    (fun w => w = 10321)
    E1052SessionB3e8.FilteredRows.ordinary_at_10321
    (E1052SessionB3e8.FilteredRows.holes_at_10321
      E1052SessionB3e8.Row841Compact.closed)

end E1052SessionB3e8.Region10321
end

#print axioms E1052SessionB3e8.Region10321.registered
