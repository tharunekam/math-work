import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R2_H1_R1_H1_R1
import Mathlib.Tactic.NormNum.Prime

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
private theorem split_heads (f : Nat → List Nat) (ps : List Nat) :
    ∃ left, ((ps.filterMap (fun p => (f p).head?)) ++ left).Perm (ps.flatMap f) := by
  induction ps with
  | nil => exact ⟨[], .nil⟩
  | cons p ps ih =>
    obtain ⟨rest, split⟩ := ih
    cases e : f p with
    | nil => exact ⟨rest, by simpa [e] using split⟩
    | cons q qs =>
      let heads := ps.filterMap fun t => (f t).head?
      have move := List.perm_append_comm_assoc heads qs rest
      have step : (heads ++ (qs ++ rest)).Perm (qs ++ ps.flatMap f) :=
        move.trans (split.append_left qs)
      exact ⟨qs ++ rest, by simpa [e, heads] using step.cons q⟩
theorem donor_allocation (cost : Nat → Nat) {pending pool : List Nat}
    (distinct : pending.Nodup) (positive : ∀ p ∈ pending, 0 < cost p)
    (primeSize : ∀ q ∈ pool, 2 ≤ q)
    (irreducible : ∀ q ∈ pool, ∀ d, d ∣ q → d = 1 ∨ d = q)
    (ledger : (pending.map cost).prod ∣ pool.prod) :
    ∃ (assign : Nat → Option Nat) (unused : List Nat),
      ((pending.filterMap assign) ++ unused).Perm pool ∧
      (∀ p ∈ pending, assign p = none ↔ cost p = 1) ∧
      ∀ p ∈ pending, ∀ q, assign p = some q → q ∈ pool ∧ q ∣ cost p := by
  obtain ⟨f, rest, order, costs⟩ := factor_allocation cost distinct positive primeSize irreducible ledger
  obtain ⟨extra, split⟩ := split_heads f pending
  have member (p : Nat) (hp : p ∈ pending) (q : Nat) (hq : q ∈ f p) : q ∈ pool :=
    order.mem_iff.mp (List.mem_append_left _ (List.mem_flatMap.mpr ⟨p,hp,hq⟩))
  refine ⟨fun p => (f p).head?, extra ++ rest, ?_, ?_, ?_⟩
  · simpa only [List.append_assoc] using (split.append_right rest).trans order
  · intro p hp
    have eq := costs p hp
    cases e : f p with
    | nil => simpa [e] using eq.symm
    | cons q qs =>
      have hq := primeSize q (member p hp q (by simp [e]))
      have qdvd : q ∣ cost p := by rw [← eq,e,List.prod_cons]; exact Nat.dvd_mul_right ..
      have ne : cost p ≠ 1 := fun one => by
        rw [one] at qdvd
        have := Nat.eq_one_of_dvd_one qdvd
        omega
      simp [e, ne]
  · intro p hp q h
    have eq := costs p hp
    cases e : f p with
    | nil => simp [e] at h
    | cons r rs =>
      have hr : r = q := by simpa [e] using h
      subst r
      exact ⟨member p hp q (by simp [e]), by rw [← eq,e,List.prod_cons]; exact Nat.dvd_mul_right ..⟩
theorem residual_payments (cost : Nat → Nat) {tags pending : List Nat}
    (poolDistinct : (tags ++ pending).Nodup)
    (positive : ∀ p ∈ pending, 0 < cost p)
    (halfCost : ∀ p ∈ pending, 2 * cost p ≤ p + 1)
    (primeSize : ∀ q ∈ tags ++ pending, 2 ≤ q)
    (irreducible : ∀ q ∈ tags ++ pending, ∀ d, d ∣ q → d = 1 ∨ d = q)
    (ledger : (pending.map cost).prod ∣ tags.prod * pending.prod) :
    ∃ (assign : Nat → Option Nat) (unused : List Nat),
      ((pending.filterMap assign) ++ unused).Perm (tags ++ pending) ∧
      (pending.filterMap assign).Nodup ∧
      (∀ p ∈ pending, assign p = none ↔ cost p = 1) ∧
      ∀ p ∈ pending, ∀ q, assign p = some q →
        (q ∈ tags ∨ q ∈ pending) ∧ q ∣ cost p ∧ 2 ≤ q ∧ 2 * q ≤ p + 1 := by
  obtain ⟨assign, unused, allocation, ends, paid⟩ :=
    donor_allocation cost (List.nodup_append.mp poolDistinct).2.1 positive primeSize
      irreducible (by simpa only [List.prod_append] using ledger)
  refine ⟨assign, unused, allocation, (List.nodup_append.mp (allocation.symm.nodup poolDistinct)).1,
    ends, ?_⟩
  intro p hp q edge
  obtain ⟨mem, dvd⟩ := paid p hp q edge
  have small := Nat.le_of_dvd (positive p hp) dvd
  exact ⟨List.mem_append.mp mem, dvd, primeSize q mem,
    Nat.le_trans (Nat.mul_le_mul_left 2 small) (halfCost p hp)⟩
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
def floorProduct (floors : List (Nat × Nat)) : Rat := product cap (floors.map Prod.snd)
theorem cap_nonneg {p : Nat} (hp : 2 ≤ p) : 0 ≤ cap p := by
  have pos : (0 : Rat) < ((p-1 : Nat) : Rat) := Rat.natCast_pos.mpr (by omega)
  apply Rat.le_of_mul_le_mul_right (c := ((p-1 : Nat) : Rat)) _ pos
  rw [Rat.zero_mul,cap,Rat.div_mul_cancel (Rat.ne_of_gt pos)]
  exact Rat.natCast_nonneg
private theorem endpoint_nonneg (stripped : Nat → Nat) (ps : List Nat) :
    0 ≤ product (fun p => if stripped p = 1 then cap (max 2 p) else 1) ps := by
  induction ps with
  | nil => exact (by decide : (0 : Rat) ≤ 1)
  | cons p ps ih =>
    apply Rat.mul_nonneg _ ih
    change (0 : Rat) ≤ (if stripped p = 1 then cap (max 2 p) else 1)
    by_cases h : stripped p = 1
    · rw [if_pos h]; exact cap_nonneg (Nat.le_max_left _ _)
    · rw [if_neg h]; decide
theorem recorded_prices (tags : List Nat) (height : Nat → Nat) (floors : List (Nat × Nat))
    (members : ∀ q ∈ floors.map Prod.fst, q ∈ tags)
    (dominates : ∀ q f, (q,f) ∈ floors → 2 ≤ f ∧ f ≤ height q) :
    0 ≤ product (WitegRefinedPrices.cost tags height) (floors.map Prod.fst) ∧
    product (WitegRefinedPrices.cost tags height) (floors.map Prod.fst) ≤ floorProduct floors := by
  induction floors with
  | nil => exact ⟨(by decide : (0 : Rat) ≤ 1), Rat.le_refl⟩
  | cons pair rest ih =>
    obtain ⟨q,f⟩ := pair
    obtain ⟨floorPos,order⟩ := dominates q f (by simp)
    obtain ⟨tailPos,tailBound⟩ := ih
      (fun p hp => members p (List.mem_cons_of_mem _ hp))
      (fun p g h => dominates p g (List.mem_cons_of_mem _ h))
    have tag := members q (by simp)
    have below : cap (max 2 (height q)) ≤ cap f :=
      cap_antitone floorPos (Nat.le_trans order (Nat.le_max_right _ _))
    simp only [List.map_cons,product,floorProduct,WitegRefinedPrices.cost,tag,if_true]
      at tailPos tailBound ⊢
    exact ⟨Rat.mul_nonneg (cap_nonneg (Nat.le_max_left _ _)) tailPos,
      Rat.le_trans (Rat.mul_le_mul_of_nonneg_right below tailPos)
        (Rat.mul_le_mul_of_nonneg_left tailBound (cap_nonneg floorPos))⟩
theorem pending_bound (stripped : Nat → Nat) {tags pending : List Nat} {L Z w z : Nat}
    {permit : Nat → Bool} {floors : List (Nat × Nat)}
    (hL : 2 ≤ L) (evenL : L%2=0) (hw : 2 ≤ w)
    (pool : (tags ++ pending).Nodup) (sizes : ∀ q ∈ tags ++ pending, 2 ≤ q)
    (prime : ∀ q ∈ tags ++ pending, ∀ d, d ∣ q → d=1 ∨ d=q)
    (ledger : (pending.map stripped).prod ∣ tags.prod*pending.prod)
    (ground : ∀ p ∈ pending, L ≤ p ∧ permit p = true ∧ ∃ k i j : Nat, 0 < k ∧
      (w^i*(z^j*stripped p))%2=1 ∧ p+1 = 2^k*(w^i*(z^j*stripped p)) ∧ (0<j → min L Z≤z))
    (keys : floors.map Prod.fst = tags)
    (dom : ∀ q f, (q,f) ∈ floors → 2 ≤ f ∧
      f ≤ max (max L (2*q-1)) (tagFloor L Z w tags permit q)) :
    product (fun p => ratio (max 2 p)) pending ≤ floorProduct floors *
      product (fun p => if stripped p=1 then cap (max 2 p) else 1) pending := by
  have actual := WitegAllocatedMass.residual_abundance stripped hL evenL hw pool sizes prime ledger ground
  have tagBound := (recorded_prices tags _ floors (fun q h => keys ▸ h) dom).2
  rw [keys] at tagBound
  exact Rat.le_trans actual (Rat.mul_le_mul_of_nonneg_right tagBound (endpoint_nonneg stripped pending))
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
def eqv (a b : Ratio) : Bool := a.num*b.den == b.num*a.den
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
def checkHeader (h : Header) : Bool :=
  let Z := 2^h.zExp
  let K := max 100 (Z.log2 + 13)
  let I := max 5 ((Z.log2 + 13) / h.w.log2)
  let inv := (List.range (I+1)).foldl
    (fun a i => a.add ⟨1,h.w^i⟩) (⟨0,1⟩ : Ratio)
  let total : Ratio := ⟨h.w,h.w-1⟩
  let raw := ((⟨2*h.w,(h.w-1)*(Z-1)⟩ : Ratio).add
    ((⟨2,1⟩ : Ratio).mul (total.sub inv))).add ((⟨2,2^K⟩ : Ratio).mul inv)
  let correction : Ratio := if h.residue then ⟨1365,1024*Z⟩ else ⟨0,1⟩
  let tail := raw.sub correction
  let fixed := ((factor (2^128)).mul (factor (h.w^32))).mul (factor (Z^2))
  h.w > 1 && Z > 1 && !(total.lt inv) && correction.lt raw && tail.lt Ratio.one &&
    h.baseTail.pos && h.terminals.all (· > 1) &&
    h.baseTail.eqv (fixed.mul ⟨tail.den,tail.den-tail.num⟩)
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
def checkLower (r : Ratio) : Bool := r.pos && !(r.lt target)
def checkObservation (h : Header) (L : Nat) (cap : Ratio) (o : Observation) : Bool :=
  let r := o.ratio
  let lo := r.num*target.den
  let hi := r.den*target.num
  let jump := max (2^o.rawExponent) (2^(1 + lo / (hi-lo)).log2)
  let upper := (r.mul cap).lt target
  let Z := 2^h.zExp
  r.pos && lo < hi && jump == L && upper == o.upperLeaf &&
    (upper || (if h.residue then 2*L ≤ 4*Z-1 else L < Z))
def checkBlock (h : Header) (L : Nat) (price : Ratio) (b : Block) : Bool :=
  let cap := b.floors.foldl (fun v pair => v.mul (ceiling pair.2)) price
  b.floors.all (fun pair => pair.1 > 1 && L ≤ pair.2 && 2*pair.1-1 ≤ pair.2) &&
    b.rows.all (checkObservation h L cap)
def checkLevel (h : Header) (l : Level) : Bool :=
  let L := 2^l.exponent
  let price := h.terminals.foldl (fun v p => if L ≤ p then v.mul (ceiling p) else v) h.baseTail
  l.price.pos && l.price.eqv price && l.blocks.all (checkBlock h L l.price)
def checkedCounts (low : List Ratio) (levels : List Level) : Nat × Nat × Nat :=
  let kept := levels.foldl (fun (acc : Nat × Nat) l =>
    l.blocks.foldl (fun t b => b.rows.foldl (fun u row =>
      if row.upperLeaf then (u.1+1,u.2) else (u.1,u.2+1)) t) acc) (0,0)
  (low.length,kept.1,kept.2)
end WitegPruneArithmetic
end

section
namespace WitegPruneArithmetic
def blockCap (l : Level) (b : Block) : Ratio :=
  b.floors.foldl (fun v pair => v.mul (ceiling pair.2)) l.price
theorem observation_at {h : Header} {levels : List Level} {l : Level}
    {b : Block} {o : Observation} (accepted : levels.all (checkLevel h) = true)
    (levelMem : l ∈ levels) (blockMem : b ∈ l.blocks) (rowMem : o ∈ b.rows) :
    checkObservation h (2^l.exponent) (blockCap l b) o = true := by
  have hl := (List.all_eq_true.mp accepted) l levelMem
  have allBlocks : l.blocks.all (checkBlock h (2^l.exponent) l.price) = true :=
    (Bool.and_eq_true_iff.mp hl).2
  have hb := (List.all_eq_true.mp allBlocks) b blockMem
  have allRows : b.rows.all (checkObservation h (2^l.exponent) (blockCap l b)) = true :=
    (Bool.and_eq_true_iff.mp hb).2
  exact (List.all_eq_true.mp allRows) o rowMem
theorem lower_cross_product {r : Ratio} (h : checkLower r = true) :
    target.num * r.den ≤ r.num * target.den := by
  by_cases lt : r.num * target.den < target.num * r.den
  · simp [checkLower, Ratio.lt, lt] at h
  · exact Nat.le_of_not_gt lt
theorem upper_cross_product {h : Header} {L : Nat} {cap : Ratio} {o : Observation}
    (accepted : checkObservation h L cap o = true) (leaf : o.upperLeaf = true) :
    (o.ratio.num * cap.num) * target.den < target.num * (o.ratio.den * cap.den) := by
  by_cases lt : (o.ratio.num * cap.num) * target.den < target.num * (o.ratio.den * cap.den)
  · exact lt
  · simp [checkObservation, Ratio.mul, Ratio.lt, lt, leaf] at accepted
theorem expansion_cross_product {h : Header} {L : Nat} {cap : Ratio} {o : Observation}
    (accepted : checkObservation h L cap o = true) (step : o.upperLeaf = false) :
    target.num * (o.ratio.den * cap.den) ≤ (o.ratio.num * cap.num) * target.den := by
  by_cases lt : (o.ratio.num * cap.num) * target.den < target.num * (o.ratio.den * cap.den)
  · simp [checkObservation, Ratio.mul, Ratio.lt, lt, step] at accepted
  · exact Nat.le_of_not_gt lt
end WitegPruneArithmetic
end

section
namespace WitegRecordedBlock
open WitegForest WitegTagCancellation WitegRefinedPrices WitegRecordedMass
abbrev rawValue (r : WitegPruneArithmetic.Ratio) : Rat := mkRat r.num r.den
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
private theorem fold_value (floors : List (Nat × Nat)) (acc : WitegPruneArithmetic.Ratio) :
    rawValue (floors.foldl (fun v pair => v.mul (WitegPruneArithmetic.ceiling pair.2)) acc) =
      rawValue acc * floorProduct floors := by
  induction floors generalizing acc with
  | nil => exact (Rat.mul_one _).symm
  | cons entry rest ih =>
    obtain ⟨q,f⟩ := entry
    have step : rawValue (acc.mul (WitegPruneArithmetic.ceiling f)) = rawValue acc * cap f := by
      change mkRat ((acc.num*(f+1) : Nat) : Int) (acc.den*(f-1)) =
        mkRat acc.num acc.den * cap f
      have ratioEq : cap f = mkRat (f+1 : Nat) (f-1) := by rw [cap,Rat.mkRat_eq_div]; rfl
      rw [ratioEq,Rat.mkRat_mul_mkRat,Int.natCast_mul]
    rw [List.foldl_cons,ih,step,Rat.mul_assoc]
    rfl
theorem block_value (l : WitegPruneArithmetic.Level) (b : WitegPruneArithmetic.Block) :
    rawValue (WitegPruneArithmetic.blockCap l b) = rawValue l.price * floorProduct b.floors :=
  fold_value b.floors l.price
theorem threshold {r : Fraction} {block : WitegPruneArithmetic.Ratio}
    (positive : 0 < r.den)
    (lt : (r.num*block.num)*target.den < target.num*(r.den*block.den)) :
    Fraction.value r * rawValue block < Fraction.value target := by
  have bp : 0 < block.den := by
    by_cases h : block.den=0
    · rw [h,Nat.mul_zero,Nat.mul_zero] at lt
      omega
    · exact Nat.pos_of_ne_zero h
  let x : Fraction := ⟨r.num*block.num,r.den*block.den⟩
  have under : x.lt target = true := decide_eq_true lt
  have h := (Fraction.value_lt (x:=x) (y:=target) (Nat.mul_pos positive bp) (by decide)).mp under
  simpa only [Fraction.value,rawValue,x,Rat.mkRat_mul_mkRat,Int.natCast_mul] using h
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
theorem surviving_bit {w : Nat} (bound : w ≤ 24989) (hw : eligible w = true)
    (base : baseTable.testBit (tableIndex w) = false)
    (residue : residueTable.testBit (tableIndex w) = false)
    (stronger : strongerTable.testBit (tableIndex w) = false) :
    registeredMask.testBit (WitegRankScan.rank eligible w) = true := by
  rw [mask_eq_kept bound hw]
  simp [kept, base, residue, stronger]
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
theorem splice {mode : Mode} {left right : List Nat}
    (l : RowProofs mode left) (r : RowProofs mode right) : RowProofs mode (left ++ right) := by
  induction left with
  | nil => exact r
  | cons head tail ih => exact ⟨l.1, ih l.2⟩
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

section
namespace WitegNumericInstructions
open WitegForest WitegRejectedCover
def ordinary0 : List Nat := [0xf0001d7d5befbea003b5777b6fdfeffffaad07db6bbebed41dda37beafb7576ed7d5803fb5f6b5ff7fdff6ac6ffabb683ed7db5a0dbdbdebbbddef7d5a0df6dad07b7afed5ffadafbeed37,
0x7ff6b7ffdadaddd01d7680fbeaed6fb56f76beddbabfed4776bad7683feab47abab75b47d5bdbb6edbc7a3aef5d7daeed631eb6eeebed7d5dedebfb5edefbd777baebdb7def7beff56803060eeeb6f506ebafaaed6efb6fab5f5b5ded2d,
0xfedae03a0f1d1be377df68dd75dd6edbabbb7bdf7fab07e803aeb1f1efa3fdff7fdff7fdffb56d83aebb6b6d061db6d77fdd7fbfebeb5efaffbd5dd5bbb47dafab4600edb5f5ddea3ef5bb51d006eb7d75adbdef56bb76376badf6b77bfafeddeedef7d5a3b6bedbab5b32,
0x1e00fed0183b4757afab5f6ebadf75efef51d7a8dd6b6d75775bdeafeb5f57680000efeeb46031fbeab6bfffd13e7fb7fbfffffffeffffbfeffffffffaffffbfffebfffeffffffffdeafa027b7fbfffebfebab7f57d46b7b7bd777bef7d5a37db6b5b33,
0x780eff7fd5defabfffed5bf6f6d7fffdffff55b6ed1d6d1b7b7bd777bef7d5a37db6b5b29,
0xdc07ea3bfd5f575e8000347b6d7df7d5d6d01defbed4dbd75edb6eebea3ad01faffbd46d747fd5debdf5a003dbefb5f7bea03dfa3aeb7df6fafeddefdbefb683feadb5b75dda3ed7afbd5d41f6bef68faad1f57fd7abbb7ddebbbddef7d5d4076bedb5f56ed32,
0x1e0003efa8fbeaeb683deb47bd689ebaf5d58ebfeaeda0ffb75d75a0dbdbdebbbddef7d5a37db6b5b2b,
0x78000e360ed7eb6d77f7dff50006f41dbbaba3eb475fd1dbda275e803b5aed6776beffaef7fd75df7d77ba3adf5bb7bbdf57d5f7f75074075d075db7fd5d6bfeffffbffff55deeaeb7683bfd7feb7df7feff5ffff7fffdbfffebd5bbadf51b7b7bd777bef7d5a37db6b5b33,
0x76b8003bdfb57d077fbfeaed756fb76d7fffdffff55b7fd5debdf5a00fbed7aa3ada37dfffebd5ddbefaf7d7af6ef77bdf568ed7db6b5b29,
0x3c007f7f57dadd7ada249ebffed46d1d77fabb680eb1b41adedef5ddeef7bead06fb6d6bb5ded2a,
0x3c01f7d475f7d68dd75afd00077401dd1df7a8edf7af6eebabeb5b5da3b5ebd1d75b7d7d6fabb6d1ff7fffd775f568dd5ddbdebbbddef7d5a37db6b5b2a,
0x3c7def406dfeffabbdf5756a19d75ffff7fffd56eb76800020078f6bfffeffffaeadfd46dedef5ddefbdf56803d7fffd6bffff51bfd6dd746fb6d6beaed2a,
0xf7b5f6b000078f6fdfb5fba83ed1baed75ba83a0deb1b75aeadd63da0009effaffb5d76eeba8dbeb5eedff6bbbb7bd7bddbfedf63df77bead1af6bfedbab5b2f,
0x76b80eb57d6fa00fb5d60fab77d1db6badbea0fd7506e0ef51f46eb5baff56fa8ef7d5d6fa00ef5bc1f5bbe8375bb7d1dd76d75eefbef6fbd5ffff6f51dda7d5bdff76ff7fdf7fdfeaf7d6800ffb563ac6d00007d7df6f51d803abbaba3aed01d741d6ed77fabb01d5f6bebeadbedfeafbf7ffeffffdffffbffff6bfebabbb7dffff6bdf5ebdbbddef7d5a0ed7db6b5ff5b5ded31,
0xf0006ebad8ebfbfabed7f7f5ad24f5daef7df7ffd7ffdab6377b7d68eb68df6f5776ef77aeef77bdf568ed7db6b5b2f,
0x1e000df7d7adbaef51f7d5dac07d74001bbeb7d7ad7bfebeba83b5f5f6d18dd75affb51bdf77aff56faeb5f7d5f576800ffffffffbfffffffeabd680c69bdff5ff6baed7fffdad751ff56bdbdebbbddef7d5a0df6dad76bed30,
0xdc1f7ab83afbd5defeda003efabadf506b1bebeb5ff6afa8000000000fa8ff5e3edd5ddda3dbeddedddedddff47ab7adbda3fd7ffbfeffffb4004fabbafad0074063da37d5ea7675bdff57dbfffeffffdbbea83d13a37b47adf7df5747afbeafbd5f5beafaebeaed01ff7fdbd5d6fa8fbdf5f6bb77d6babbb7bd777bbdefaba89bedb5f56ed33,
0xf0006fabfbfa8f5f5776befab7f5f5afaf7d7ffdab6ded76d1d76b68dd5ddbdebbbddef7d5a37db6b5b28,
0x1e0003dbb7d5f68dd75d1d7db580ef41efa89effaeaddbaefd5ebeaed07fdbbafbead1df5b5d5ddbdebbbddef7d5a37db6b5b2d,
0x1e003aff7fd41e80df57df5efaf7d5f560875f477afad7fffdffff55baf5f57683b5b476babdbdebbbddef7d5a37db6b5b2e,
0xeb80deb775dfeaffabd77dd75a8000e831dafd5d4df7ffd5db7f7ffd757477dda3b5debafbefb5deb5b7b7b7db7d01f6badbf5d5b6ed1d6d1b7b7bd777bef7d5a0eec6fb6d6beaed2b,
0x780fbeaed6efbfabfafad7fdabfeaffad7d5da00def51ff7fdbd5d636df6eeeeeffabfd4756bdbdebbbddef7d5a37db6b5b2b,
0x3c00077dd07efebfaebeafb5afa83bd7d5f57eb5f5ebeb7b1faeadbdeadd1ff57df5a000ebb5d763aedda036eef7bfeffbfedff7d5d75f51d1beaeedf77aeef77bdf568ed7db6b5b2f,
0x3c01f7d5df77d5d6fbfba80f47a0c7a3efabeddb5d5f575bb47fbfabadf51b7b7bd777bef7d5a37db6b5b2a,
0x1e03ed75b1e03b76d6db5d5b6ed1d6d1b7b7bd777bef7d5a37db6b5b35,
0x1f6b603feffabadbf5ffff7fffd56dbaf680eb68dbaf76ffb5dbdbdebdeedff6eebdf77bead1f6bfedbab5b28,
0x76b803efabac63f5ff6a37d76f7d5db41d6d1d76aeedef5ddeef7bead1d7db6b5b28,
0xc76b80ea3bbfed6d007abf56b1f5f7ed50fabad75b7d77d6ffef6800fbeaf5f5bdafab077af5aeadebd7d5daf6d075dada3db41df7dadd5dbb7dadf7ebbbc758375d6fb463ebf6ef76f7bead1da0ebac7fbff6ffbd7575d7db75bdb6b5b2b,
0x3c007df51db475f7d7d75f57dad80368e8ebaebdfd1dfd7fd57fdab603d0013d07f575d0063b7aeefe83ea0def7401dd07abd0063bbdfd1defbfeffbfeab6fb68ebad1beaeedf77aeef77bdf568ed7db6b5b2f,
0xf07d580ef75efdfbd5f7fabeac1df7abeaefeafffbfff6d001f7d5ff6eadf5075db476e0dbbeaffbfeabeaef5ebeaed075b476babdbdebbbddef7d5d41d637ebda9ed6ed1bedb5f56ed30,
0x7fd603adf5bd6e8ebebed47bd5df47ebadbf7ebaddf51dfbf5d6efabfabffefefffb68f001ff7fd5d6c1d7d7d6bfffeffffaac1bebbb5f51bfeffabad75dd7d5da0eb68edbdaeaf6f7aeef77bdf56bad8df6dad76bed2f,
0xdc007daeb60fd756ebd7d5d7b683ada3b47befb5babb76fb5befd777bb7bdf568ed7db6b5b28,
0x7800eb8313d10ebad1d13dff7fdff51ebbaef7d47dabaf5deedefaffbfeffb7defab50ceba03a0dd600c7589278ffff1fffeffffa03a3aeb75feebfdff5ffff7fffdffff7fffd56eb7683dffff57fffdbbb40013ba7ef401dee9ddef4777bf7fbfffea0273efaffffbfffebfffeddaffffaff7fd5fb51b7b7bd777bef7d5a37db6b5b2f,
0xf1f407daeb6f57aeadb768eb68dbdbdebbbdf7bead1c6fb6d6beaed29,
0x1e03d741d1375ff7fd5f6f7b5d75d7fdb5d7e8ffff7fffd7fffdabaeb7683bd7d5d1b7b7bd777bef7d5a37db6b5b35,
0xdbbebb75f51fa83d63df57571ed7df5b7d6fa0effb51ea3babf7ddea3d475db5eeeeef5ef76ffb51f6bac01f6badbf5d5b758e8df5f6d1eddbd5da3ada37d5f5eedff6bd0775f77ddebdeedff6e37beef7d5affb475ed7d7fb6ead76bed28,
0xf007daeb6ebad7aeadbadf6d1d6d1beaeedf77aeef77bdf568ed7db6b5b2d,
0x3701f7d5debeadfaf5affb56c7da3bbadaeed7b776bdbaebfd5f7d7b5f6da3ada37dabbb777aeef77bdf568ed7db6b5b29,
0x10f4637efdfa8e8ebd6dbbeb407d1b7b68faeadae83db41fe8ffab7adb41febab6baf7fd6efbd7f68ebae89f47d75affab6eeedea00f7d7debfaac710ed7fd4756d6eb75ef5dd01fff7ffd5ff7fd5d5a004818f5ffffff7fffffd56dbb40001027bfffeaebaea36f6f7aeef07ed8edf6f5fdfedbefbd777bef7d5a31f6b476bdafb6efdb6b5b28,
0x780000faf47d6dd07b6e8eba03e8fafb5b1b5baeef7a83bababeedb751dafbd68f7d5dd7dd7fffdffff7fffda837f7fdff7fd5eddf7dafab007d7fff77fffbfffeffffaa3faffffbfffeffffb56fd1fafadf7dbebed5d75ff57db4000007afaeaffebbab063ad7bab1efa800e8fad75ff501ddd5f563df5dd7775dd7dadafbdf5f6ac76beaeedf77aeef77bdf568ed7db6b5b33]
def ordinary1 : List Nat := [0x3c01f7bbdf57dac7f7f575b07ffd57ebffed5bb6f5f576803affb7abab01fd6b71efbc7befa7beef7ef5d6d1ded6bdbdebbbddef7d5a37db6b5b31,
0x1b8d89b5f7fadf5b53afef549b5baf6ed001bdf57df5d5b07df576b6fbb5ff6adbfeaed01db75a3ada375776f7aeef77bdf5683ed1bedb5f56ed28,
0x3c07daeb7d5faeafabadd7d5eda3ff5ed75bea377fadaeedf5befd777bb7bdf568ed7db6b5b28,
0x1ef6bed600000fa037ad1f5dec01f5636ddefa8c006ec63df75f7b6bfeffbabeffaa00fbab7da8036fd8dbfec6df8dbfffdff6aeaeb0074747b41d1edf63a3dbed8f6fb7f6f75f6badf6efdbdff77d7fffdedda8c01d007bb01d1efba3afbdf47b7daea3df77df7b7fdefbdf7d7fd6fb7befbf5ff5ff5fabd6ed00498dbb76f6f504ddbb6eda000c6ec018ddbb6ffabfffeffffbbea0002007d7ed5d5aedfebd63b5aeaf5adf6edfadf6edfb5ffff7fffdf7f5dd5f7d51b07fffdbffff6df7dbebed47fdefaeefdff5ff6b5d776ffb407dbaea3edd7576da03efabefad6efb6db5f6f6f6b5f6daf7af7bbdbaffb7d8fabbeeeefab41ed01f77dabd5fd5beddfd5beddbeddfdd7daffffbdb51beaebfdf5bab5b33,
0x1dae003ef7d75ff6edd77abefbbebed5d580c631b5dda304df7dafab5aeed1d776faaffbfeab076eedf57df5d5af41df5a3b5db6beaedb41dada3b6eb6bfedd5776eddb7aeef77bdf568ed7db6b5b30,
0x3c0077efea3a3ab75b7bf6ef7d5db7bbefdfdfd7d5a4e8ebad0007680ed07507475753abaf75fff7ffd56eb768eb68dbdbdebbbdf7beaea037db6beaeaed2e,
0xdc07df57db580fabaf5d7d5bad7abbbabfed476eed6ef56d0018f4063df7d41e8f7d7dabed75af7d5f576803bbf80efafb56eef7bfea3bfddfeffaaeb68edbfd5d5ddbdebbbddef7d5a37db6b5b33,
0x318ebf7ffff57f5ffd57d6fadaf41d7d7fd58df7efdff56f5800003aeddf51d5de377f57beafb5f57406375d6bfeffbfed5d1da3a036ddd6b7df7dafd5775f51da000ff5d6e80375e8ddfdff5d5db76bab8f7fdeb6f7a0faf5bbb406dbf5f6aed7bd776836df6aed7aefeff6f7fd8f7efbfedff7ab41ebad7ddbebab5b2e,
0x1ed5bafaffeaebbb5ebf7eadeb1ff7fd5b07df5000075ebed5d7abad001d7afb575eaeb5eed1d7daed7af63d7777defede83a7bef5ff6a0000dd5bab6beffbbebfb5f6effa8eba83ddf5df75fbeb77ababa887e8037d6bfffeffffaaeaeb1da03b5b46d3ddbde8faeeebb5ef5ded75ebbfbfdbdff63fdf7fdbfef5683effadadafa83d75f76faead7d5f6d30,
0x7bdafb58003fd7d47f7f576b750757fdb575d6bffed5d5d63adda003a8000300068d83a8ddb76dcddb76dfa8ed75ebd7fd5d1d077b6aed76be837d5d75fb7edfc37aebf6fdbffd7fffffffd5ef5d7df546c40dbed5add6bddbfed1daf41df7dd5b5fad7d5ac75eb76bdebdeef6ebfedf63df77beafb5007b5dbfdf5babeaeaed31,
0xfedae03ed76b6fd756d8ed6eea3ada3007faef5a89031bdaf5f56b5dbb747d5dbdfd7f7f5fd6fb776f7bead1db5dedbab5b2e,
0x1e0031befb5ddb75f560ebd7fdff756dbb47df57df56d1b7b7bd777bef7d5a37db6b5b2c,
0x3aeeadd475d5ba8f460dfd77adf6d6f51fd7ff568030db5d1f7ffd5d4777d4006fadfddd75ff7ffea26ef5ea0ea3d7d407dbee8e8dfffd5abefabd5ef777d4006fb56fdd01df40747aed751bfbfaffed75dd7f6feb5fbf55fbf7ed5af5f5007df575b75ad6b5ebfed5b60eb77501d6d183aeb7daeac49d6b5aec1deb5f56b838fabeb5afabb777b7a003afabb6bad77aeba35defebfbfa03abeaeb7afebfadfff7f7ffdbeefedfefa0dda6f7def7fdbfef5683b1b475deedb7d7dab5b37,
0x370000007a83df51f6badd401faead76d01ac7df575ebae8375d6fa8ebadd407aeadbead7d5d7b6800003a0368eb80c69bdbfffd5f5f76ba80ebadff5d7aebefb7debed6beaeedf77aeef77bdf568ed7db6b5b2f,
0x3b5c000000000075000001d1d5ac7fffffffbfffffffea0003b5ed01f46daf6bb5ed60003bad001eb5dd6b1f56bfffc7576baff6bfdffff577d57eda00002001c0001806dd4780008001dc7fffa80009b681d6b7ba000e81eac6dddfffef7fdfeffffa03ad1dd0eb5dddddfffeb6ffff7fffdffff6a000038f680003daf5000077d40007d5836ebfff475fffdffff57fffdbbeefd0001d1bbaf4001ba83746ebaebaeb75d76ff5bbfaebabb77fbfdffff5ffff7fffd75fd5ffff6dedf55da80000e8d001c751dea00003eda000ddf5a3bd41ebef5779aefbaefeaffffb7fffdbea83b46fabbe8375d076bb5d75f5d757b407efabad07776b6ffb5d5ed757fdb576bdebdbeda0003ad018eb59eeaff7fd41d6f471baddbdf57fdeafbfaa0219e8ffff7fffdffff7fffd575747dfd6bb5b5db68ffffbdf57568ddabbb776f5ddeef7bead1f6b1dafb6d6bbd5f6d34,
0x9c76bd5edfb5701ba0e8dc76c1bb6bbf55fad7df6fdea0f51ae3ef56dd1ffb6add68fd6bedfbd401ead7d5d1f6beafbebfebbb7a803efabb5bdeafabd68c6ebad75006036eb5da037583eb6fabeafb683d5d6d1f57d5ddbeef5dde03a0efababeafeb754eaebffeb54eb75afadb41d75eb47ffd5d1ba0ebb5bd1d1bb5bdeb407d5d1f46dd5ebfb5ddebbb77bdf568ed1f6c7dad756ed2a,
0xed71aeb5ba80f5ebc074746dff57fdea00371ddef7a34eefdebffea8000c706368e03b78eddafffaa3ea3fed6bf57d6beeeb7d5d1d46fab750007a3a3753a26ebd000000004efabba800dd6faed4004dae8ebdfeb47d746fbfabfffeabad6ea3d1ebaefbfc0768f4018f01bee37efb54f4007f507d476badd5f54e37d5effffabfffef500001afa03abd747ebffebffffffffeab1ffff6b5fabeb5f775beae8ed46fab76afafb776fadaef6fb6800fb5d75baebaf5faeaeba3add8fafadaedbbb7d683ae809effabadd1bbbabbb77bb7aeef77bdf5683aba3b5f6dad7d5f6d36,
0x780f575f6baeb7ebedd5b6ed1d6d1b7b7bd777bef7d5a37db6b5b2a,
0x27efd57f6b700001b036bba0f626ddfe03b53bbbfddfeffffabeffa8dec4df44dbefbfeef7aebbebfff5d46dbd8ffbd5b3777fd6f6fff7affd5b6f6fdbfebaefffd751d1c7d5b3775ef1eb6bbfb56f7fd5f6adbdef50001eb475f51bb7dea0eb5d6fdffbfdff75001db41eba3a83e8fa80e8ebbe803d68eb1d76ffbff6a0000fd7ffaa3aac75afd513df5639f7fb5000606efec7ad7af7dff7fef7dfed5df46f6ffdbfeabbd5d04eb401b4768df6aeefdaef77b1d80d6d6d6bebbdfb6f5ff5fdf7fefefffd5d40000744ebadac75fed5df54e036ef7efea03ea3b7c7fb7fefebef76ad1efdadf6b6efda0003adfed401f6b747d6bd6d6ea00eb6ead01bdf783aceddff57addbf6fbd5ff7aba83a0dac1b68ec6ef3777effffbbfffdffff55d5d6ed0000700dbea01b5c31bbeeffff57fffd775f76ba8dbdbdebbbd8374000069ecf7ddf7fafbfdea03add0eb1d7bafbefef7fd5ff6febd5180301ba3018f67bee9ecf7ddf7effdfeaeef7500076a30001d6bed5f5d5f5a00f5ba0df6ad1ddbf6aebb518fab1da35bb7bdbeafbeb6b7bdeea3126d1d5df5ad6fafffbfaa1f1da3addd5ddac07ad409edf56dbbfd5afbd01c3efefed757802075bbd5f5ead7fd5dbfbfdbfb6fffbfdafbdf568c7db006efbdad756ed36,
0x1e00fbeafb6bfeffbfedf5add683f7d5ad7756ea0000eba83aff57d5d01dafeafabaebd46ee8f5bb8fabbe3eaefbefabfed5badda0dddef5ff575d751b7b7bd777bef7d5a37db6b5b30,
0xed7001f7d5d6deaf5d5b6ed7beb475b46fbfd7abbb7df7d7af6ef77bdf568ed7db6b5b29,
0xf001dae8fad1befb53d7eb75f7d583f475d6fbbfeffbab6c7aff5ff6b6edfb68fbeada31bd76d776ef7dfaeef77bdf568ed7db6b5b2e,
0x7f6d007af6fdabeb75c01f55d5a3af76f6f47f6afb56f8eaddafbeffaa3b5b78dbdff5f7ef57d7f7feabeffeabeffbab1ff56bda838ddaf5db7abd58f5627d6befaeadb4ffab5ed400071babbd5a20007a00f689eb6befab6fdeafabdef5f7fffaffaffffabfeb7d401eb1ea31ed6efdeaf5deafbebfebbbf7efea000eb475f7df576beadd75ddaffbfeffb56c75d6c1d77dba8eb68c4eb53af6d7d5dbb7b6befbbefd7f7f5de0f7bebb7407f46eb6fadbafb47af5d77fa8ff5bebed1eb7dad0001021dbb7d5d7f5fea8ddadd5b7b4007a80003eb5d60f51fabab75de00f5a027badd7fd7fd5ff57bbfafffb5dfbfafeddbb75ddefab476d1ded8dbed75756ed2f,
0x76b8000000ec768de83eb46fbed1baedd7d5d4006375d6bfeffbababac76bb777ad0013c7deaffd0006206dff7fdafbeafefefefeb5d463ac76db76f76a87adb5ebbedb53b7abb7dfebfedd5ddbb783af5bebdf77d6b75bbbebd7b77bbdefabed4076bedb5f56ed2c,
0x7f6d701f6badbf5d5b63bba8eb68c4ea6f6b5dbb7b5defebfbfaef76f7bead1db5dedbab5b2e,
0xf7b5f6b006fb5d7df7db5bd5e803d68e8d1f5627bfebab6c75da03ada363bab5f57bb7fda0dbbb5bb7d5d7bd7bdddbfedf63df77bead01ed75fedbab5f5b5ded2e,
0xdc000751ba3bd1efbed1f7d5f6d6ea0318dd1baeaffb56eb768eeff5ff6baed751b7b7bd777bef7d5a37db6b5b2d,
0x3c0007575d1d5d6dea3efabb5ba83a3b575aebad7fdab75bb40060ea36ffaffb5d76ba8dbdbdebbbdf7bead06fb6d68fd6d77beed30,
0x13d70077da3ad77df6fab075d13fd7a3b5076fadd68eed6befafaeaebabefaa03a3df7c7baf7dff51d1efbe3dd7beffa8000fbda3dfb401fafa83babebafab07d6ba00eebfd1dac6d7febba3baff476b1b5ffaee83f57f5000004f41dff56809deba3bd4637ebf7ffd77afd7ebfefffaef5fafd7fdfff5ff5d575d5f7d576ff5ff577bd6c76fbbea3a3af6fb46f7a0eaebdd1afb5076ebabd7af5df5bfeb7deb6f5fda83ebaf5faff563aebaf5eba83d7d5afab7b4ffd5b6f40001ff7fd7b5f6a0003ea03eaebad077abf57fa8eb5b7bebbbde8ffdff5dbabfddbeafd7db5f5d7fd575f7d1d77d751bd7beaf75b418df57d74075efaeaed7afd57d5ddaef56dafbdfd8fd468fbd6ef6e80ed80ffbfea3756b5dea3fed418db7fbeffabdf56e80c7603ed5d6b5fa8031d5beafad7476c76c0746ead6bedef7a83a80eaf5afabdaf7d5f575ebfb400076bb5bed7afbeafb5d6ebda8fbeaed6ea0febeb5ff6add6ed0018c6df5febfed75daea36f6f7aeef10378ebadf57aaea24eb5bbad6b6c1d6d01d6d36d1b7d75b7bfb1d1b41d77abbd6f5d0063aeffaffaffaadf57defedbbdbef7d5a310ebbc6f6d75b68c7db1b5d6f5636d757d5f6d35,
0x7f6d700746fbed75f575beb5d756f6b5ebfeffdababad76bea3d756dd6eea0eeeb6bfdff56eb68fa8ebbabd6b0fbeadf5fd7edab5dbb77db5defebfbfaef76f7bead1db5dedbab5b32,
0x7800036b76f7a37befb57befb506db5f7d5f6d01ebf06eefbe83befbf7befad1b5daff7fdd4736eea000030013db5b41d1d8ec6e8dddef5ff6afabdf7575bb4013ebbfd7fdaebb5d46dedef5ddefbdf56837db6b5f5b5ded30,
0x370000001dbbea0fb5daeb75001fda8fedf5758ddebadeb5ff6add7fd5db40007fd013dff5ff6ba00031f56da04de80e8dd753aebd7bfffe8ffff7fffd7fffdaf7bb5d46eaeedef5ddeef7bead1d7db6b5b31,
0x1baeaeeaeeffa83ebfed7a8ffa8da0d4ffdab413effeffeffea0eb75bd7d5ebbefdfbf5f1efaf7bd7d4063ffb1dc6dfd400747d5ebaf1d1eebddea9d7f7edebfbd5fdbbbdfd5f7d76bd7bddf7dab7ac01fdaed6dfaead80d82136baebc75d7aebd6f5b476defaeb4075b46fbeab8d77df5bdbd1f401f57d7d6fa831bb5dbd1d6bed7d580dfd5eb6d0060c76bbfc6ebdef7fd6ff7fed7d7abe3dedeffaffb5fdabeddbd7063b5f77b7de8f7b75fdabd77f7fb7bfec6faaefd57bef7fdbfef5683ba003afaf41c1f475d7ac26d7d7ebfffffead76b47ad1bef7d57ddbebab5b2b,
0x1e00000eb01bd6c1baf47b7eef7f7fd475b58eb5e3df56eb47b476ed7db7b7b7d5ffff7fffdffff6a003ebd47b01f57af5efea3b471b6edeadbd01d5aebbd5ffff6afb5beb407abd7bfffbfffeffffbfffea8f5ffff7fffd57575a3edaffabb6800003a8ef56df475f5dd76800eb01db1bb5d6df501d6f57d07d775d75dbbbdea03afadd1d75d63ad6d7ad7bfeffbfed5ffaa3eaf5f575d6ffaffb5fdaeba83ef56bdbdebbbddef7d5a37db6b5b33,
0x1e003ed75b1faeac6ffabb683ada0dbdbdebbbddef7d5a37db6b5b2a,
0xf007daebb6b76d1daeaf41d1d76bb776bab6dda3ebfead1b7b7bd777bef7d5a37db6b5b2b,
0x3c01f7d5dac7a8f5e8f5aebad7fda8dd7afabb41f47fe8eb7775bbb5ff6adea3b5bdbdebbbddef7d5a37db6b5b2d,
0xf007df576b75afaeb5ff6aebb47d5d7beb41d6ffffb568fabeaeedf77aeef77bdf568ed7db6b5b28,
0x3c7dbd01ff7fd5defab5df5a26dbd01eba0fa8fabdad76bad7fffdffff55daed7d5da0ffffbfffeab76b68fab5edef5ddeef7bead1e8df6dad7d5f6d31,
0xdc0001d7addda3efa80faedadf7df51d1b6fab76bb5ddafa89f5d7d5d5f5a0eebad7fdff7fdabebebeb7d5d6bb5f6eefd5db4001d5fd57dada3eaeaeedef5ddeef7bead1d7db6b5b35]
def ordinary2 : List Nat := [0xeb80003feb407576b7d5df5d75dec0013d6ffa8ebaf6efbfba83efabddf7b7dfdedf7abab18c07db5d756babeb5b5b7a09efabead8dbd7f6affb56dff576d001d6d1babbb7bd777bbdefaba80ebedb5f56ed33,
0x2001fa8f51dbd76e803b7d476f7e00ebb477dfbebdffd400000006eea74007efebab6bbdf7fd41eba3a31f5d8f7efbaeadc07d5b8eeda3dbabb41da3dafab71ddb476dd5daf7fdffbff7adf5bef5fda800fb5d6c1d75ebab77d5ebeaed075b476d757b7bd77783eafabdb5ebfbfdb7dbbdefab46ffb5afb6edaeadd2f,
0x3dd001dbbbdbfa8fefeafb5ba8000ebbd603a3add1f5493d7ffdab75bb41d6ef7fd7fdaebb5d46dedef5ddefbdf57501bedb5f56ed2f,
0x1d6fffb5b7af5deb00006ee8f7ddefb7dfa8fefeaed6ea0000da00d683b5f75dd757ffdab758ed0075bbdeffaffb5d76ba8da7bef476f5ef5debdfdef7fd8efefbfedff7ab41e8eb76b76b7ddbab5b2c,
0x1e000ef7d406e3dfdafefeabdeb4757da0db68faebeda3eaeeddfeba803a3a375d7a3afeffaea3aebd7add77aeaed7d5da0eeabbb4043d7fffa80ffaa3ab53feaffaaf57a021df5f6ea3af7d7575bfffdffff5ffff5d5f7d7d47da3ff404f1feffaffaebfebfedfd7dfdff5751f56bdbdebbbddef7d5a37db6b5b36,
0x1ef6bed603fbfabed6da93a3aebffed5d75a3da00eb747d5bef5af76ffb5afadf7adbdebdeedff6fb1efbbdf56836bdadfedbab5b28,
0x1e000031ba0efab1debdf7f51fdfd5f6b68843e83ea6d493d7ffdab75bb401daed7e80fbddae80e3bb7fc777bddfeffaeff7fdff5ebaffbfeed751b7b7bd777bef7d5a37db6b5b2e,
0x21ebd68ebaf6b80003b74075bebfd5aefabffbeffaffdf7fd7d5badd01fdfd575d1ebabbbd413e8dd5eb776ef001db5dfa803d775dea3ac6dd7fab5d7bbfd477b77b7d5bafabdaf7f6fef5000741d5c7beafabeaeda3abed1bb5f6d6ebead7a3afeffaeadbabdaedb477afab46eaeedddebbbc0006375a007eaf7bda89ffbfeab5d5efa800e8d80f41d689e83adf407a37d7afeaf5efbfeadf7afffbfff6e03eaebad7d68eb5f5bda3afdefeff7bebef6ef7bead1d0077a826fad6fb603da0e8c768ded75af6aed747affb5aeadd35,
0x1e3fb5b7bdf7da00fb5d631faea31bdafabb41d6d006f6f6eda3dbaeedff57b5bdbdebbbddef7d5a0fffffaadbae8df6dad7d5f6d2c,
0x3c007683df46eaef7d47df575803d5db7571b6efeb41dc1bac7d1f5d6bf5ff6a3aeb6ddd6bb5f576800e8ebadff57fdff6f5a0ff5ff6ffb75d7dad1f56bdbdebbbddef7d5a37db6b5b31,
0xf1def7df6800fb47a3aef5d63a83f5d463afbeadbd7eaf5f57683ada3eb6b7b7bd777bbdefab41fff57a3bd7fd7beebadbaf56ebae8df6dad7d5f6d2c,
0xf01f6bad8ebac6baeb5d5b6ed1d6d1b7b7bd777bef7d5a37db6b5b2e,
0x27efd57f7ab7adc07aeefbdfdb40063b5d7bb476f6efbefabbb5edfdff7fdbefbebead67b1eda31d1fbb137de3feb68df7bbdf41e3a0c6fbb07a37dd89bef5f56f7df7ef5ff7fdff6add6ed1ff7fffd775f568dbdbdebbbc1fb47d7adfdedf6fbdf568df6dadf6ddb5d5b2f,
0x3c01f7d5d631dac6ebad751beaf5f57683ada3b5bdbdebbbddef7d5a37db6b5b2e,
0x3c007da00eba836b7dfd7f6aeb7fad1ed5ebabb5d1a3af6df5a003a0e8dd06f7bb1d7bebbbd777bc04f7fd5df5ff5bafad1f57dbdbdabbb76f77aeef77bdf568ed7db6b5b2b,
0x78fa03ed75b7af5d5badda3a027bfeeff6ffbd5b46dedef5ddefbdf568ed6c6fb6d6beaed2a,
0x3ded7dac01f6badb8debab6307d5b775fb6baf7d680eb68df5747001da0e03ac6edff6ad0efdbfef41dadbaffb57d77d6dff68f46df77efa000f5b75b7d747fd7af7eedff7affb5f6f5f77afbbdddbfedf63fedaefbbdf56800df6baed7db7ed7ebf6dd5a3bb5d1f6f6a03b47b5feffab680038363b76fac63bfd5d6d6fab7a375daea0f46fab71d6eda00f5dadd6ea3d763dfb775b60eebfedf6ddf5fd401dea0fabbafbafb41f5aed7addafd5bdefabad075d756c001f56eed13ae8f6fa80ddddfafed7abdafbeed2a,
0x371f4076ddd44f5f68ea0026ebaddebdd81d75dbab7dddf7f50007d56ffa8ffabbdabaf7503b7d7dabfeab5eb77dbfeffdabab180de837ad7fffdffff55b75ed76d1dada376aeededebbbddef7d5a3b5b1dafb6d6beaed36,
0xf01f6badbf5d5b6ed1d6d1b7b7bd777bef7d5a37db6b5b28,
0x1eb77401f013df8ff6b5747d5d5babadbd5ebede031efc04f7e3fdafffaad800fb5d6c7f5f5affb5626fafb5bfeaeda0eb6836f6fbf6b1fefab68f47d75befdac7fbeadbddfb6f6f7debbbdef56f6fbdef7dfead01bfb6fab5b34,
0x1ef5ebbd600fad7f7f576bac751dabaeb5d7bebab6c768eeac6f7bd47d6d1b7bab77abdf7a3adbd7af7aef5efbdff63bfbeffb7fdead07a376b7ddbab5b2b,
0xf0075ffff56fbefababfeaeeaeed7d580c6ebad7fdff7fdab6dda3ed6d1b7b7bd777bef7d5a37db6b5b2c,
0x780fbeaeb7d5faffb57d5d6ed1d6d1b7b7bd777bef7d5a37db6b5b28,
0x3b400756fe8d75f7f46bafbfafaea00f5adbaeebba9b1b757fd5f51daf7f5ae00009b5dadba00eb89b75a75ed71d7b5dfabdedd0ddb7ed7fd44ddafbb5bbbfefefffbfafffb501f7d5dadbfafad7fdab6df5aeed1d6d18f563ed8fb6036ddd6ebaea376bb5ad77fab5dbb7db6b1fafadf57b7d5befebfb7780875f7eda000e0fbfa00926d1eb6dfbfafeb7ffdec75ff51db7af7af5f5f577afafeafffbfff6df6edef7d5a3b6803dbd5d0183a3a03a369bbb6ef575d5f6c75ddb1fbeaebadd5d5b33,
0x7bdafb5800336ebd466dfeaeba03af5418c1f5efb5d6f7f6800fb5d6c7ebab77fd47b6803ada9b75eedff6bd7fd6edef5ef76ffb7d8f7ddefaba80ded6ff6dd5f56ed28,
0x3701ff7fd5defab7d50cebaffffbfffeabeae8fb5e0eebdeb75ed7df5d683fffeffffb7abb5bea37dabbb7dbb7aeef77bdf568ed7db6b5b29,
0x3c00777df7d476bf77df7d7d5afab7abbb401d5d1d5d180faea3ebff547a8ff5ff7fdff6add6ed1ff6eebead1b7b7bd777bef7d5a37db6b5b31,
0xf007daeb6fd756c6defad1d6d1beaeedf77aeef77bdf568ed7db6b5b28,
0x4f6d70001d58875756ef7dd7476bab7beaefbd68eac768dedf576bd5fdfeda00fb575ffefffabedefaba8c43c1bb5ffffff7fffffd51bebeaed076b68eb7b7bd77780eff57d5bed1ef5eb7dbbbdefab4637c7d5dadd7db1edb5d5b29,
0x7bd7aef5800fb475f6d7abebad1d8e8e8dbfebab5d63b4007bd5ef56003a8275d6bae8fafdf57a8e380ebdbbd5b5dfea3feddd07fa3ea37d757fb7fdb5f57a8da701edf56d7d5efbd1dadd5d6debdebbd7bef7fd8efefbfedff7ab41e8f6b7ddbab5b32,
0x3c07df576b6eba3fd1febfeabfed5b6ed1d6d1b7b7bd777bef7d5a37db6b5b2d,
0x78fa003a376bed077d6ebaeebaebbadf5d683ad7fbfebaf7d756dbb477affab46dedef5ddefbdf568ec6fb6d6beaed30,
0x3c01bbef7fd5d63adddbddf6fef5756301ba0dd6bfffeffffaadb768ed6d1b7b7bd777bef7d5a37db6b5b2c,
0x3debd77ac01fdaeb6fd756d8ed0701badfb5ed7fd475b46dfb5ed6f7de8eb1ed6debdebbd7bef7fd8efefbfedff7ab47d1eb7ddbab5b28,
0x78003df7df575f560fd7fdff7fdab75ebeaed075b476babdbdebbbddef7d5a37db6b5b28,
0x1e000ffa8ebed75d757df51da36d6bb6bedd1831d5d75a03ea31bbfeb7beba8df5f57683feddd7fd5a3b5bdbdebbbddef7d5a37db6b5b2f,
0x1e03feffabbdf5756e0377a0eb1bbd6bfffeffffaadb768ed6d1b7b7bd777bef7d5a0df6dad76bed32,
0xf007daefbeae8dbabafb6bd5fa037fbfebab75bb47fd77f50eb5b5eb5e027bfe809effa3fdff7fdbaff7fd7fdeefabfeaf51b7b7bd777bef7d5a37db6b5b2c,
0xf01f7d5dadfd5f76babfabad7680ffb7fbfffebd5d7fdbab7f51b7b7bd777bef7d5a37db6b5b28,
0x76b8037beadebeadb75debbd007daeb7d47ebabea3aebfeafaf7d683ada3df6b1bffebd5ddbefb7aeef77bdf5683b5f6dad76bed32]
def ordinary3 : List Nat := [0x1e03efabadb8db6bfed5b6ed1d6d1b7b7bd777bef7d5a37db6b5b2c,
0xf01f6badf571b6d757d5d6ed1d6d1b7b7bd777bef7d5a37db6b5b2b,
0x1e00fbea3af5debed7db5b1edbb6dd5ff6adb768ebad1b7b7bd777bef7d5a0df6dad76bed2e,
0x13db5c1db1ed7dfeb6dafaddadfded01f7d5dad8c75d75aeadb768eb68dbdbdebbbc4f6ebdbbbbef7d5a31b68ea038eedf7fdac049a4def6ffbbfffdab5b7db75edb5d5b2d,
0x1e00ebfdff57df5edf5756e037d0777d6bfffeffffaad8df7d68ed6d1beaeedf77aeef77bdf568ed7db6b5b29,
0x1b803bea0edd47aeb5f6baed6dd7affbfebab6ffabb4075b60debbebefb5768eb68dd5ddbdebbbddef7d5a37db6b5b2c,
0xf1f407df576b6fbd77dd6bfed5b7daeda3ada375776f7aeef77bdf568ec6fb6d6beaed2b,
0x1e000fbfebaebefbeafedafab076bbaeb683ebd6f5a3ebd7d6b6dde8db6f5d5ff7fdff6add7aeeedf576da0eb68ed75776eef5ddeef7bead1d7db6b5b32,
0x76b83b406f6b7df7d5dadbac6f5eb5ff7ab6df6d1d6d1bfebd5ddbefb7aeef77bdf568ed7db6b5b31,
0x3701dbed75f6b7ebaebdf6eadbb5be3eb5d63db5f5f5adbb7dafbdedb475b46fb5776fb77aeef77bdf568ed7db6b5b2f,
0x7dae831eed1fae8fd7dfffd401d6bac01df51adadf5007daebbeafadadd75b7b001fabb5b800ed6d7aed69b6036ebbefbd4631f6d6ddf57edd5f7eac7fa3d5e8debbb58faeff5756e809d689d68fbf6badf5f7d6bb5beff5f580ed5bf57bf7ed75ebfeafaebed0077dd75b7f5f5affdd5b1befad1d6d1beaeec7adf6b7df75db41ddd6f77c7adf6b7df77f7dffefebffed7f6f7eef5ddeed1bdbf6ddef7bdf7fab40768eefb5f6fb6fab5b31,
0x3b5c01e89e8eb7dd6f5d0006837ebfeade83ed5bb77a3ea36f5d77fad7fdbeb40004f7d7fda8f57daeebefbedadbadaf58fa89e3d7dad4f6b5effaeadb75eda3feffdbeebead1bfebd5ddbefb7aeef77bdf568ed7db6b5b31,
0xf0007d47afb5d76b1dbb5bd7fdff5d58dd6ffabb41dd75a3e8dbdbdebbbddef7d5a37db6b5b30,
0x75d5f5bbd6ea3b5c076f41ff575f5f576b6eebbddefa83feffabb5bb6bbbebeafaeb5ffff7fffd51efabb5f57db41d5bada3eaffaf5776fbedebbbddef7d5a0ed7db6b5f7df6bdafbeed2f,
0x1f6bed600fb5d6ddf6b7aeadbeadd7d7df5a03ada37d5f5eedff6836df5eedf77af7bb7fdbbaf7ddefab477b5f5fedbab5b31,
0x13b5c7fd01df56375d6dbaebeae803b4768c1efb7abd7ef5aeebd6fef680fb5dadbf5d5b6ed1f5b46dedef5dde277fab76ffabbfd5bdbbdf7bead01fabd77bf7d7aa6dc6d6f7d18cebbeb7b5bb58dac693bb46f7bdff56df6df6dad7d5f6d2a,
0x371f4007a26fabeb7ff7ffd5f6f7d5dafaa1fa3ebeb47beb7ebdff5ffffff7fffffd57d5d7debdaeda00003d00768f6bd7401bbd7afb1bafb77baeef7f5f6ef7eff5dfffffffeffffbfffffffffffffffebbfffdffffffff5ffffffff7fffffffffffffffeabb5bea376aeededebbbddef7d5a3b1dafb6d6beaed2c,
0x1e8ebed7a8eeadde80dd6d1d1d77fd46edaf6fbed7bb6ffae3776bddaf776ea00003740707add5bada031ba377fbfea3ac6fbaf6fbd77fbfebbddb77aeeed4007a80faebfeb7d75af7d5f5aebf507aedefaeadfa3ad7df5b5fbf5fdbbba83feffaebbd58eb5c4eb68ebbb5bebffbffa8f7ebf6f7afdfbf7ebb507eaed7fd7feb7d1da36038dfbbeaefbbb7ddf5f57d7d6bfb5fbf7e89da77f5babebabda26fafbd6fafed74075ebefa8e83baeeefadf5747bbd783af5f7dafd6fab5fbf7ed5eac00075effa89bfbfabeb471b7dd400776ebafa00ed1eebd76beea003b5d7a275d6bebfeb6f57df7d4075f5effffabfebb57768f6edb7add5ff5adeedfbf7ea36fb401f5f6bb5da80e8fafbbdbd5dbb68ed6f463fe809effaffad6fafdb5075b75febfed7fdb5eda80003f5dd46eff47db6b75bebfebfabeddfdf7d77deffaffbfed5dbb68ffffb756f4603ebebff5fea003d03f5ffff5ffff5adf5fb6ac1d5d7ddf77ef7bf7ef7fd7fffdaeb01d6dd63aeed8ec75d6fafbed46b6f5dedd5edd5deef7d4433dff7fddfeffdff7fed5ff7fd5bad1daef57ebfaf7fd5d777ed7ad80ffbfeaef7d5bbeb50cebaffffbfffeabb5dad7683ab76b68fab7b7a0ffaf5ddf7daeba3ebd7befb40001803d6ebeac7d7a8ebd7beaddefadbabb5d76bebdf6adddbeed7beafb6fbdb7defedfbef58000ed1b0136c075fd019effd5fd57fdabdf576dfeadeded7dfb58ed75bebeebbdbf7def5dde9df5ac6bdf5aedadbbddd6ff7bdef6ff7fab406ed7fbfeaebaf6df56fbdf6df7ab5b32,
0xf0063d7dafb5ff6d6fd7fdff5d5b6ed1d6d1b7b7bd777bef7d5a37db6b5b28,
0x3efa803d5babe8ebd4075ed7be800eb8d80db775d18e376baf76bdddfa3aed00076ea3f68f5fa31f7d478ddddfafbeffbd47defffba0f475f5beb63ed5ed7d5d6d7ff54751f7f5ffdffd5d5eadfbf7efd56dd01bd01db7bfdad1368f7efdad1b5eafeff6d00763e3e3b7c776b7bdff5f7fffb5ffff7fffffddf55d77a800fa83d41d75ebddbabb5fe3daedd5f6bdff77ddd6debdfb7fdfebfeffdfffb5ffff7fffffddffffffbaaebbd5ffadb600f468375a27bfefbea3a0eba376baedeed1d6b1d8edd775ddef77fbfefbefb7d5d6838dd75a0ed0000740071d40768eba768f575eebaebad1dd689e36ef7fd7fffdffff7fdabaeb5da0000301d1dbfffeeffff7fffdff7bfffeffffbfffefdf6bffef57fdab46dedebfbdfdb77bef5ddefdbefdefbfd5d41bae8f7aba83d1ef568eaef776d7406ed6fdb7d5f56ed32,
0x383a37af7af7b400183af68000fd5d7aea3a26ffaffafaffffaa003eaff57fabefed1fdfddad80ffd57b5ed0777a8008777f7fd5bffbfbfbfdbffef501f6badbbd756dbb6bb7680eb68dbb5bbd5d7776dff6bf575d6fabbd77b7bd7f7f77f6dff6eed777ddefabfed413b5ba3ddaedfedbabef5180f407575eda3bdaeea00275f6baf5d6b5befb5f7faf5f6d1dfbfbb001f501d683add7d6fabdd1bbbd777aebbd006fd5ebbeeefbbebef5f60375f57afb7db77afb7683583c7bea0d6eddf5fbbf77d7df747befb7df7d7debed5fff5400763ae8ddf5f5d075f5d75df4006bad7d5a3b5deefa837ab46fbb5daefabaeeefbefefd406efafaebe80fa8dd7d5d5a3afbb47568df76bbeafbd474775adb7a8ffd7eac75d7a0ebeaf5bfeaed76bbb7df7daf4fabafddadefabdf5f7dbd7f6b7daa7d5dac0189ff5ffff7fdffff57bd51c06d01377fdff576aed7d5ff6bafbdbfb46eddbaeefb58fb1fb51d7d407dab757401d1ebabaebbd6f5b76dfdede83d01fb5bd75da38ed7afaf6ddbdef5f57bd7d5d8db6d36db7eddefdfbd7fdabfabfffebadd75e8eebd6edddbdebfb5b3dadefed635ddb75f7dd7fffdeffb6d7fdff7f7beed37,
0x1ef5ebbd63e800fb5defabada03a3a37af5d5bafb476d1ff7dfffeba8fada3757effad7bef526fafb6db7af7aef5efbdff63bbf7dff6ffbd5a3b07bef7abd75f56dbed6fbb756beaed2c,
0x4ed7076bb6d075ddeaf5ebd6fb401fdfd5d63076b758dd75aea37d7d5da0fada3adedef5dde2776ebd7b77bef7d5a31d06efdbef5d5b7db7db6b5b32,
0x780ffbfeaf7beadb80d8eb6bfffeffffaadb768ed6d1b7b7bd777bef7d5a37db6b5b2a,
0x1b80eeffefffabefab5a19baffffffbfffffeab6fb5db475dada376aeedef5ddeef7bead1d7db6b5b2c,
0xf01f6badf577aeafabadda009ef7abadf51b7b7bd777bef7d5a37db6b5b2c,
0x1dae0e83efabbdf56df76bfed5b6ededa3ada37dfeffaeeaeedf77b7aeef77bdf568ed7db6b5b29,
0x780fefeaed6dfd7d6bffed5b6ed1d6d1b7b7bd777bef7d5a37db6b5b28,
0xdc01f6bac63f5d46faedefabb683aed6d1d76aeedef5ddeef7bead1d7db6b5b28,
0xed7000001f501dac1f6b8efa0ed6ea3a8efa3be8efa36ff7fffd7575aefaefaefdfbfffffea034000001efab4007d1bd1f44003d6fad043df7dd7feaeb07ad1f41e8fa24f5d401bdff7dff577beafab7580df47d7d6bfeffffbffff55b1fad7faffabab63fdff5a3ada37d7fd7f5776dfefbfebd777beb7bdf568ed7db6b5b30,
0x78fa03ed75b7d75aeadb768eb68dbdbdebbbdf7bead1c6fb6d6beaed28,
0x1e003efa8fb5d63df5a3ea3ea27aed76bd757d6daeb5da0ffb75d75ff6bad1b7b7bd777bef7d5a37db6b5b30,
0x276b80038fab74637b77bfe80eb63ad6f7dff5f7afbdf7febefb5defefefedf7d5d40768e83d6fabbd7d6beac76daf41db5b71d01e375beadbadf1bd8dedf57f7dff7f7feab6f1b5ef6f57fd6edebd6fb401f5a341f5137401d1efaffb7fdb5a27bfeffbfea375dd77beaffbfeffb7d5b80d8ebad01f7ddf51d89deefa8e8f1fffe3aeaff5feffffaffffbfffeffffbfffeab75bb47fffdbbafab46dedef5dde3eadd5ddb1bd777bef7d5a30004f07576beaed7a3fdff57bded5d1bd6d7db7db6b5b31,
0xed700747d18debebebebedadfffffffff57da83feffabadf57ebfffed5f575beda0f7abadf51bfebd5ddbefb7aeef77bdf568ed7db6b5b2b,
0x276b80ea033b5e80ef7f7fea8ebdeaeef5eb7da03ed75b77aeadb768eb68dbdbdebbbc701eaf406eed37aeef7defab460ed6bd6d7db7db6b5b2a,
0x1d6befab775eb7f7b476b8000ffaba3ebd63beb6803efabed6c7df75df75affb56effabfef5efad075b401f5dbaef47add6ebd768fab07beba3b75d75ff5637ffd7abbb7df6f5ddeef7bead001dfeb4768fd5f51d76bfeffbfed6b5d776fab63b5f6dad76bed30,
0xf01f7d5d6ebbd7fdabaeb7683add1b7b7bd777bef7d5a37db6b5b2a,
0xf007df575b1e0375d6bab63ad76d75d6edbdb475b46ef5776ef77aeef77bdf568ed7db6b5b2c,
0x76b803fb5d63ea3ed751f575ebea0f7aeb7bbfabaebf57d5dda0fbd5d6fa8ed1d780ebb5af83f5adf1d7a07dad6fbadaf75bdfb5ffff56bb76fbd63dfb5befebfb77bb7bdf568ed7db6b5b2d,
0xed756debd475daf501d1d75bebfed7fdaebbbd1d75b7dafb5bd75fdfed47dafb5803efabadbf5ff6adbac7d6dd6ed6df5f6d01d6d1beafb7af76ffb41d7ab6eeb7d7fdbddf5f77af7bb7fdb8ddbdf77bead01ff6d1eb7d476d7b5f5fedbab5f5ed7ded28]
def ordinary4 : List Nat := [0x1e03ed75beafebeb5ff6afabadda2071ddffaffbfed7bd5d6ef51b7b7bd777bef7d5a37db6b5b28,
0x3d007a3d1df5baeeba89e827c01e8f5dea27aeb744f8fffff57ff7ff7ff6a0000000000fb475df5bb7a8000e803aedbbd47d46ffafaffba83d076da7af6a1d53a7776bffefffbfb576bd5bb741ff7ad1c06ddefab6d7fdeb5ed80efbf576b6faeb5ffbab6dda3ada36f63bb5dbd5fdfedbefbd777bf6fef7dfead1f6a375b75fb6fab5b36,
0x3a00087b47eefa8faee26f8fa37df6af68fab7c4ff6b68dfa3af57dfbfafbf7f5ee3df47befbefbefbd5edfb50001af47ba8fdd1dbee8fdfd5e83b7dd1eaf5e8f68f6eddefbaebbb77beffeafdea0000003ddedf46e8edbedf7a80eedbeea9b7baddf7dd536fafba8e800c063eaf5af1aeb7df7dafefeeaed7f5603ad75f568f6eddba3db776b6d6dfab6dd013ed7ad7d680fabfead43aebdd77d5eda27daf5afad77dfeb7b603ed75bb5faeaed75aed013df5bda7b7aeeb68d6f600ed1d07af751dd6b6eb6feaeeffefefffb6ef7debbbdfbdbef7bdf7fab468c006ebbec7dba009bb5b406306fbba276fbedc013df7dbf7fd5b7fdea376edd5fff57d5d6db5fb6fab5b35,
0x3c0180fd7bdda03d5bb4760fbdbeeb75ef75d75d76effefffa8e3fed5daef7d5fff7ffd756e0363ada0ffb5b1eebaf1bed6e8defd76b7777bf76efffffebfffffeffffffaadb768ffffbfffedef6bead1b7b7bd777bef7d5a37db6b5b30,
0x1e03ed75b71b6d756dbb475d6d1b7b7bd777bef7d5a37db6b5b2c,
0x7df6bd7fd6b47daeeaed75ebb71fab5f5afbd5b7aebf7bfb6eeaef5dda0f53bb5defadafbeafd5f7ff7ff7ff57d5d4001b60e0ef1dbffea3d6fffa8e8fba83ad821f58fb7f57f7abadbb741d0637d63dfd77b575ed803feffabbb7beafbead8031368675d7fffdffff55b6ed1d7dad1b7b07d6b7adfb5da3eb5d6bd6fdaebd5fdfedbefbd7778ffabfeadf6fef7dfead1d76fb44ddadd7edbead76bed31,
0x1e03feffabed6d375375ffff6adbed76d1d6d1babdbdebbbddef7d5a37db6b5b33,
0x1f6bed6003affbfebb75f5603efabb6bb5b018c71beaebad6bebeb5ff6adbaffa8efa8fabebed776faf6fad01f5b7aeb7d401f56ddb1ed76bb775d1d75a37fdbd5f6f5eedff6bd076c6daffbfebdbb77bbd7bddbfedc7d5efbbdf568edaf6bef5fedbab5b2f,
0x1e03bdf7df576beadfd7d6bfeffbfed5b6ed1d6d1b7b7bd777bef7d5a37db6b5b29,
0x1e03efabadbaf5d5b6ed1d6d1b7b7bd777bef7d5a37db6b5b2c,
0xf01f6badbbaeb5d5b6ed1d6d1b7b7bd777bef7d5a37db6b5b2a,
0xf01d777df7d47b7d776bea0ebd1d71d776eff575dbeffba83eed7fdff7fdabfffeffffab6fabb5f576800ed63b5bb0001d01d1d70001c04eeffff8ebfff8efffeffffaffffbfffeffffbfffeffffb5fdfd5f6b00000000000000768ebac0000000740004ed4f5b6ebb740004ed6dbae813ff813f77cffff57fffffffdffffffff7fffffffdab77a8fab7b7bd777bef7d5a37db6b5b35,
0x3c007df576b747f5f5affb575ebfeaed01d6e8faf5f6bb58dbdbdebbbddef7d5a37db6b5b2a,
0xf1ba3f6b5dea03af7ae37b7680fbeaeb63eaebeaeb5b6bfed5b6ed1d6d1b7b7bd777bef7d5d41db5ed1bedb5f56ed35,
0x6e00fb5d6edac18deba8df5defabb683ada3aeaeedef5ddeef7bead1d7db6b5b2a,
0xf6f5f5803efabadbebad7fdab6dd6ed075bad8fafbedebbdbaf6aeba8eb68dbbdf5eafad7476d7bd7bd77af7deffb7d5dfdf77d5a3eb6f7ddbab5b28,
0x3ed707eaf51d77abd4dbe363ef577fabeb136ef576def6f6dff6a03feffabed6c6e8376bb5eb53adaffffb56dbfffeabaed7b401f7da0ed7583b5d75ebd1a3ada36ebdda77beaeedef5ef76ffb775efbbdf5756ed2f,
0x3c01f57563efabb5b1d7fd57f5f5affb56fafabb47d6f7dd75d7fd5d6d1d6bdbdebbbddef7d5a37db6b5b2e,
0x7803fb5d6fb58e36daea37d7d5da0eb68eb7b7bd777bef7d5a37db6b5b29,
0xf001efbeefdefdfbfffea3b7fbfeaedf7f7fd5d5a0000f401d06c1daefa8efbbfebea0f5df41dd77d7ec076bbebf6fdbb53ededdb5ffff7fffd56eb768f77fbfdffffffff5ffff7fffffffd5daed751b7b7bd777bef7d5a37db6b5b32,
0x1e00eff7fd5f7b5bef5627d5bafd5dbaffffb577d7d5da0eb68eb7b7bd777bef7d5a37db6b5b2c,
0x6e0003ddb7d47d5bdf507adebf75d756d007df51f6bada003fa8fe8fa8efbafeb75f5f5affb56ebfeaed00075d6eb6dd6db76dbdaeddb77aea3fedd75d68dd5ddbdebbbddef7d5a37db6b5b2f,
0x1dae00fb5d6eac7ebabdadf5f51f5fafabbb41d6d1d7eed7bf7efebdfbf7affffab5ddbeb7deb7dfd7f6ef77bdf568ed7db6b5b28,
0xf1f407daeb6fd756dbb475b46dedef5ddefbdf568ec6fb6d6beaed2a,
0x78003ac757af5f68dbb75d5d7683afabd7d5d77bbebef51faffbfeba8ddb777bd6bb77d47b76d75d6ebb75d5f5aebed76bfeaed0000077a03bd1debac0007d01f47d7007bd07aea1ebaf5e0275875badd757d7bfffeaed6ef5b47fdbaeaed75edddbeac7d5bdbdebbbddef7d5a37db6b5b31,
0xed701f5f7fd5f5d7eaebabeaed60fefbfffabeffeafbffab41dbbadd6df7bbef77defd475eef77bea3af77bb7beafffabfbfb4076b771badd6edfdffabefeafbfab5fdadbbdbda80eb76b7ddfb7f50776efebea3add6dfd757757f47f6c7f6c1fafadac001ddeefa8ef77d5f5b5f1ddbfef5b7a7d5f576ffbff6beadef6ff6bbfdff5ff5803aed6be8ebeaefbfbfeadefa83746fb5b77dfffd5dbb6fbdffff7fffd5b7fbeafb77dea3b6f5d768fd776b6baed76eedfd5da8eb7d7d77bfa80f475d5df56dfdaf07ad1eb5f577d5b776faea0ebaeb7f5efac1f5b7afd5fabaeddb77dadf7abeafaea0fefbfeafbdfd5f7bfabd57f6bbb7b576def7eff7dfffeb77fbfeb6bdbb400007a0febeb413dd68ffa3fe8fa376b7addbd7affd5d06d4f5ff7fd5dafffb501fad1fad75feaebb7faffaffad76baffaffafad5fd6bbddf44df5f5afad77bbebea03e8ebbdfbffea3df5d7575001eb1c680ed63ac6bfea3d7fd7fd7fd68ebaeb6eb6bbddf5d7aebbddf5f51ffffff7fffffd540008126ffffaffffaffffaa03eb75ebd7d75dbd75f5fff5771d75ebd7fd5ddf577bdf5006ff7fd5daddd5beaebeefafa83feffabadd6beaebeefafabf5ffff6affad777d5daffabb7bebbbeb401fafad5f5ac1f5bafabebf575f6bbedd8eddb7d77dbb1dbb6faf51f6eed77b5ef5d76dd75debed7bd75db75f5001d6dadaeb6d7a03add75eb6f46fe3fdff575eb6ebfd7b5d6ffd7b5d6fa8fabefdfbfdfeffbfffd775776ef7dbdbd777bbdefaba83ed7b476bedb5f56ed36,
0x7803a3aeaffebaffeafabbabfeb6daeed6fef6800000eff56bab5a003b401dead6b5a347d775b5bb603efabb5bea3ad1b5d75affb57d5d6ed001f5756bd5e8ebf8ff7fd5d6fa8dbdbdebbbdf7bead007fffdead76f404f7fd7f575dd58fa0dd740076d77460031f5babdbeaf747d75dbaebdab6c6fb6d6bbd5f6d35,
0xdc001f7d5f6f7d5dad821bd7e8fafad7f5f5affb5603efabbdf576b5ebeaed075d68edf5b5d5ddbdebbbddef7d5a37db6b5b31,
0x3c01defabedafbdf5adeaed6ea00c1836836f7bb5ff6add6ed1d6d1b7b7bd777bef7d5a37db6b5b2d,
0x1e003efa8ed637b77eea0c6ebad7fda8e36dbdd5f5a03d5bdf5d46f7f51d1daea0fabbbda37ad6f6d76afabeda003aeaeaf57af5aff1feffabadf51beaeedf77aeef77bdf568ed7db6b5b31,
0xfbeefbeefaf7751f6beddeeda00026d1f06edf5dd40007fdff5747add68ed77befaea3eac7e80030631febfffeffffaa389eb5bebea00ebbe8fafdb5bada3aebd6efaf5d6eef5a00eb68e803b7afeb5d6b013ebfaad8fafbf7ef5dfedd401ba9bd1feffab74740075c1eeed6be803ae0f775afafbf7ef407d7a3ad8ec6eb77fbbfdbb5c07beaddb5f41eeedafafbd1d8dd6fbeddadd77fb46ed77683af6d6deb01baed07475aeb0001dd7bea0eb8edddefbbedbbbd6eefaf5006b1d76b01d71f1f0768ee8e38dbfeb8fd5d74776bd6ddfbbeea00e3daf6dd001dd7b5f7e3da0edfd6d8edfd6dbfebfedd07b6d83beb1df5b76f401ed6f6d7b7f7fdd7dde80d7c7b47db6fb6dbed8f63b76ddbaedb7b7f7fdd7af6bfbfdfbe83d75badd6f40001db47d5b76baf7d77d4757d6faddddbbbef5e8377d1bbeb6db7b8eedf5eeffbfeebef7dededf7db75fdfedf7b060ed76db404daffb6a37b477f6ffbfedaefb7b5baffb01ddb5df6bddbfedf60ef477000775f576edbd77b76f6ffb5eef6ebfbfdbefdeafbda80000fb5d5dd4007deaebbd683ae83b76ebb6ded475df7edf7edbbdee8fafb77dd7bfef5e803c6edebefbac7afdbf7fdd7efadd7d5f6bfed7efaf576eeaeaed2d,
0x10e003af6da3f6b5e80fbeaed6debd757ad7fdab6dda3ada36f6f7aeef077ab1aef58f7f6898f537dbdbaffb5f7bead18fb60fded7bead756ed2b,
0x31ba0393df7c7befeaeadb58037befb7d41f7f7f7efeff5ff6aead9e35dfeeaffbfeab6fb5db47b5b46d7b1fa3beb7b5dbbef575c7b5bbaf6efbd7778ebb5fb5bdef7bdbdfead018fb7db77ab5b2c,
0x3c01ff68deb7eeb407a8f680ebff5a0c071b6febefabed407d41df506eefa3edd63af6eb7c76b7bbbd5f4075be8f5d6fbdfdbedd7debefbe8ec63b6fdf7dfb1d6f7ff44c7fefbeffefbffbd40000000000756bbb7d5d47d5fd57af47757756fc7b5bbfa80d741d7575adbb5fe8ebfaadd7affbfea3fababdbef77fbf7df1d5d75defbf7ffd5fd47756ede8ddf5d75076803dbd6bbebae8dbeaeaf75d1fffff51db75bb5d7daeefbfd57fd6fadbd7adf683eeb477dff5776d000077dd075d6fbffba80fd75ebeaefdd5f6beb5ff576800ea003768363dabfad706c7d46ec1d6dd5fd571ed5fd6bbaeb40189b76bbbde3fffc7fbfffeaebafa8ed768dbdbdebbbddef7d5a03d83ebd77d5df77d7b7ff6af5b58df6dad7d5f6d37,
0x76b800fbeaed603ebeb7d58db56bfb5f6b5ff6afb5ebeaff5ad76bea3aeb6bb5efad01bfdf57fbfeaeb68fa8dddfbf7ed6eaeedf7daf7d7af6ef77bdf568ed7db6b5b2d,
0x76b800003aed1bb6eddea0eb41dadaeaed76ed6ebbdf51d68eebb75dbbafbebabfeffaeefbd583375ebb501d7680ebb46ebb763aeddbbd77befb7d75bbbdeffbfeffaadb75b7beb47fdefabead1befdfbd7abbb7df7d7af6ef77bdf568ed7db6b5b2c,
0x1e03efabb5b1d6375b475baeaf5eb5d5b6ed1d6d1b7b7bd777bef7d5a37db6b5b2f,
0x76b83da03efb8031e803a3bb5d41bb7ddfbdabaebbbeaeae800c6fed5d5dea03f7ea3daeba3bbd5d1d758faefa00dbeefadbeeefbfab8ddb7751eafadd07d5e8efbd5b6d77ad6ebed7a83eda03fd41fea0dddaf7d776ad183daea31ffd6d7ff55f07803d580f56ddffaf6bedaffeffeabbeafbdbdbaf7ddbdbeaf7af5bed07abad6d37f55d5d5ddbaeb7aeef5001a37df6bafab6d1ded6b5b6bfeffdab63efbbfeb5f6fad6d76da3ada376aeedddbd777bbdefab41f7af6beda3b5f6dad7d5f6d35,
0x7bddafb5803ed75838fab5bac7d6bd6831baeb5d5f57d5b401f55aebbb506b746b75afadd5d6bd6ebbb5bfd6b6dbbb5f5077beafb6d7680368ffbfed5d6d1f5efab407af5faff57dbaff56ebd6bb5ddadbfed0018eafbd5d6fad7adebedf6d01ff5eae80fd7fd47db5ff5aeb7577bebbeaf7aeedeef6ebfedf60fd6b75ddb5df77bead075768ef41bab7daf57afdf5bab5b30,
0x1dae003efabb5b7ded77b5affb56d8eaeafa00000c00018ffbfeab7d7beb475d6d18ebfbff7feffdaffaeaeedf7fdaf7d7af6ef77bdf568ed7db6b5b2b]
def ordinary5 : List Nat := [0x6374007defdb56f7abdad80003feb5fa8ebdf5775007eb5bea3afb5d5d76eb75defabda9bb5dd77afb757dea03feb5f506fad6fababb57500063a8eba3ad75dab6ff7fdff6a03751aed4775bad7d5d5f5f5768fad001d6da0fab6bb5dad001da83b51d5d68376bbaeadda87d5d5bb5eb1d6ebbfd5f7d5ddfdf5bbbdeffbfeffb7fdff7dfdfd7576d476b7b1f7addabeb475776fbd5f6d6f7d75daedbeb5eedadd7f68ffb5af6d7dadb5d7af6efbd7778eef7ef7b7bfd5a031f6fb6fab5b36,
0x76803ed5dbfedddd5700741bd7bebaead060ebfe000c1f0060c6c6ef7fd4063dfff57fdadad1dfbaefdd775f401d68dfab7a800fab1bfebfffed77db6b41f463dfabf6b5a0ddbd4757fd476aeb407db5f6a0cf6cf6fabef7fbfeaed76b77d01daec018db407763badf7ababadf7afb47401c7d75ac6fd6fbfbd47fd5f57d6f77d5aebdf56ebed7a8003feabea36ea0fb475f7d6beffaa0faeb401d5dada3eada31febfed5d5d1f7bfebabbeb5b5db68003b51dabb560c69bdff57fdbbaf7bdbeaed46ed5ddbbb7aeef1f47bfedff6d53a3afb5f6dd5d6fabab075af5b5dd76bfb5f6badebbb77bdf568ed1f6c7dad756ed34,
0x78003b41bbea0031be3eb46fbed0776f5dbafbfd5f7fd500007e80e8e8c7fbfeffbfeffbababadda00e8ebac001d1d75835ebb7adb137effabfeff7fd5fff7ffd7ffdabb51b7b7bd777bef7d5a37db6b5b31,
0x3eaef57df56fdf56fddfaa307b4000018fad6ded1dd5d77d40076f6bfeaebea3febffffea8ffafffffaafb76eef568fbdfb7c75add475776ed6fb776c77befeac7babbdd5ddbfeeff7fdff7fedf7befbea83f47ebf6b5fb56a3dfd7ffabbd7f5d5ff6ebfedd757747a0eeb5b5bdba8edadedd41f57addd5aeb47bd6fefeab7ac01f7d5edad8e83ad75d6bfed5b1d75b476da03ada376ae3abbef6ebaf6f41af401d5f75deefbea80edd1bdbafaafaba0e8dd475f6eb5f5f6aeb6babbd77beaeedebbeae8ebebadaeadf6bd77f7fb7bfec7577abdf7bfedff7ab41dd76d7ddbebab5b34,
0x3c075d7f6baeb7ebedd5b6ed1d6d1b7b7bd777bef7d5a37db6b5b28,
0x3c7fd6bb5ef5edf6d01f7d5dad8c6ebd7dead7afaaffb56dbb475b46dedef5ddefbdf568fb58df6dad7d5f6d2b,
0xfbedeeeafb58000003ed47df575ba83f5d5aebfea00ebfdff51d4001dad060000df56dadd80d8f6bdf757ed75af5befabea21baebad1daf5d6d7d77d68000813dff575edaea31eda9f574ebbf7efdfbd7fffd7507b5ef5aea3636debbdedd76f6eebed6ffeb7d5b8ef5bab6debdf75b689dd6bf7feffdffbff7feffdebfffebafadff7feffdebfebadd77fb41d6df5b5d1d76ba036fb56ebac0741ed7576b77680e80d83d6ebebed47d74075da3af6baeed7defaeafaf7debdf5ebebdff7af7d7bdbdbafeff6fbd83feaeb75eedff6fb7dead07571bab7af7ed6bba80c0001ddf4006ed3dff75747fdff51d5f5f6bb57d77afdf5bab5b31,
0x7407dfdfdd07d6a3d6fbeebeffa8f5bd77a8febffab5ebd7ed5bd600fb5d6dfaeadb1da03ada369eedef4137dabbadb1beaebdebbb1b6ddfdfedeffb1fefbfedff7ab41eb7ddbebab5b2f,
0x3700001d1befb5ebb75f560fd7fdff756dff576d001f7d5f7d5b46eaeedef5ddeef7beaea03afb6d7d5aed28,
0x3bd68d1ff56003abfea6dadbbabfeb5e8f6f76b6eda36dfbfbfbabffebffefffffaba8eed7db47f7ff7f7ff546f6b00007daeb603f5d583bdf56ed75ebd77fa8eda003ada3f5f6bb5d68edb5d5c1b83ea000204f1ed7ffffffe3fffdffffffff56beb8003fedad6fbe0edaf6bdf57efabb40fa8df507f575f5c71f5a3af5bd7dead7d700076dd6b7c409effbfeffab5f5c001dad6fbe0edaf6bdf57efefefabdfb40006c075b6c1ddebbfd5df7dd5daf7ae00d83bbd7d5df6ae89bebbefb580ebd6f77ab6f5c06f5f6ba31bebbefbeac075f5f5eb5eef56ebdfdeefbdfdbf6f7befec7beedbdadfef7dfedf7fbd5a0f5b5f1bb7fdebab5b30,
0x1e003dabadecf7ddf7dfdea3bb7edf7abfed58867afbfffdffff558e3abd6f6f7fb7fdffb56dff57683b5b5d68dbdbdebbbddef7d5a37db6b5b2d,
0xfefeed77b580fb5d6f5d75eb5faeaed76bea3adda00f575b47d5a35ebf6d001bd47df683bbebfaadd5fafdbf6f6adc7df68eefafeadd5f6f6adb7dfed006f41df7d7fd6bb5ef47fdff56eaddaef7f77f6dfff7ffefdbec7bbddefab406ed1daeedb77df5bab5b28,
0x1e03fbfabedadbed41db58ddafbedabbbabffed5b6ed1d6d1b7b7bd777bef7d5a37db6b5b35,
0x1b80003efabedaddad831baf5d7aeaffb56b7d77fabb68000cf4f1efabada3aeaeedef5ddeef7bead1d7db6b5b2b,
0x875d68075e8f75ebab8000eddd5dd01f5774746eed1beadf6ffdffdaeaffdffdadff6b7dea0003ed76b7407ebaba03ab75f5dd7fd5db401dac01d47df56d77fd5deb7475a0dd7d83bb5f576b6faebeded5dbb5d5ddbdebbbd3dfdfdfdabb41f56b077d5ff57deadebfb5ededdef7d5a31f6c7dad756ed31,
0x7803ed76b6fd756c75b6dbeda3ada37d5ddbeef5ddeef7bead1d7db6b5b28,
0xed700001ba3ed75ba83f5d5aeb1daedddeb4013e809effabaf6d75189def8f7d5d471c0775dbab6fbf7ef5dfedd5ddbb6ee376b777d7af6ef77bdf57501dafb6d7d5aed2b,
0xea3b5c75d01d7bbbeaea37fd475bfff7fffffffff57eb1ba00ef5afbfad6ef57580ebafb5d758eae8dadb5f6eadb768eb68dbd83add75bb5ddafed7dfb5bed6debbbef5dde0f6ef7ef7b7bfd5a031f6fb6fab5b2f,
0x780003bea003afb5d751e377f57b501ba00daefabbaed5b7d7defa803001d1bea8eeb6b5beaeea8fbeaed6ea0eaed5f6bed6bfed5aeb7680fabeafd5e8f5feffabaf6d751b7b7bd777bef7d5a37db6b5b37,
0x3c001eeaed0756dbd1dbdaeeedf7d4756bbaf6b8deefafb6bbdf518c76efab6bab580fbba83a3aed76eedf6eff7fdff6afb56fafbeaeda0cdddef5f7d5b475bdbdebbbddef7d5a37db6b5b31,
0x3fb6b8ed68ed76eef6d7f6f6fb6803ad1befb5d7d5bf5ff7fed5b63addd475b463a0ddd50c6ebaa6ebd6d6bb76e8db776baddefebfbfadbbbb7bdf56837476d77b6ead7d5f6d29,
0x78f7b5f6e8009d01ec1b476a6f51d7fbfeae36ebedf575750430ebaffffbfffeab5d6ed0001bbeada370daed6d7e8000801f5701f3fdffff57fffd775f76ba8dbdbdebbbdf7bead1e8df6dad7d5f6d32,
0x6e0000ebefabafbeb5bf44fd1fafdafdbbbbbaffb56dff576d001d6d1babbb7bd777bbdefaba80ebedb5f56ed2d,
0xf01f6badbf5d5b6ed1d6d1b7b7bd777bef7d5a37db6b5b28,
0x7803ab6bb75f6bafb5bf5f7bab6dda3aed1b7b7bd777bef7d5a37db6b5b2e,
0x3fb6b8000fbfbbeafa8fda80000310f583c6f8df77d40638ee8f5001eaeb43d75bebbfd4001d7401ea9b68036f7bb407475c7ab009b6ed6fafa80fad750000001831c18e3ba3ed7fffd5d1df5fdfd51f5a3fadfd6dde81ef7dfd40001ddae8375d63aeddadbfd006e8f6f7fc7bfeeaed80fac1d758ebbd007b77df5beebb6ffb5d47fd60f007feb4049bfeac75756ddeb8df7bda00033d756eb000776e8ebb76dfeb7bfeea3dbebbbfbd1f507b1d77aefba3adddfdebeffbfbfeebabbfeb6fffadefb7fdeafffbfff6fffbddbef7b680003ae8eed07daebadd4006efafd756eb1d6eea0ffaffb5d7775d462746ebdf7d5f54fd6fab7bd6dad76ed8eb6d77bfafefeb6eeedef7d5a3feaeaebeff6b476d77b6ead7d5f6d34,
0x3b5c0000775ed741dfb7dabd7edf51f6fafaeb7b5d47df576b75077dafb5affb56ebed063683d8f5b7d5bb5ddf5a0f5f51ed7fadfed75edaea37df7faf5776ef7df5ebdbbdb7bdf568ed7db6b5b31,
0x1e00ffab5df5c7bdf7ed1db5afbd7d68ed6baeb7dafb74007daebadd6df51bab7d75d6bd756b7d5da00da75a36d75dbb6b75001d60eb6df406fafb56eadf57db40001027809cff7fffd4013c001ebb5be8f5beb8ed6ef137effafd7f1d75ebdff7fdff6aeb00741b475d835a3aec75dbb75dfffeeffff7fffd56fa8fabeaeedf77aeef77bdf568ead7ffabab7475f6dad7d5f6d30,
0xeb803efa83a8ed76b7506376bb5affb56e8edaffffaafbfaeebbd7adaedb475b46ed5ddbbb7aeef77bdf568ed7db6b5b28,
0x1ef6bed600fbeaed6c7a36d756baeb5d5b75fed1f6d76d01d6d1b13afbbd5eedff683ebbfdafd5d7bd7bdddbfedf6377ddefaba803daef6bfdb757d5aed30,
0x7800003bb401f5007bea037d76eef5ddbeafea8dfb1daf7d76d00001d0063b6b5daddad0139d7f0001d68000dff01d1d67689effa80fa80ed1dab6ea76eddbdf506eb5bfadfcefffeffffbbfffffffdffff7fffdffffb57dff5401d0756b06da000000000003ea003a2000000074007d440e8f1d1fff3fffc000180d1d68063675be00189f518e18f9feffffffff89edab7edab7f3fffdffff7fffffffdffff55d5d1ffff7b7ad76b5b7db406b4603aeb9d75fa0003a003aeb00000001000000370063aea75be4debf5fe3add6bfd6ff7fffd5ffffffff6ffffffffbfffffffeeffffffffb7d5ffffffff6feff5f576a37d5ddbeef5ddeef7bead1d7db6b5b34,
0x76b8003efabb5837d6bbaeb5ff6a03a3bdedabad7db5f57db6bdf5a0fabada3ef57dfbf7af5776fbefaf5eddeef7beaffb501dafb6d7df756ed2d,
0x3ae000e8ebaebac1ebb68375f56f51dafa800c603ebed5eedbbd5d6a75bb77fa8edbed5edf51d1eead7fdaffb6a3d5ffff5aed7575756df6803a000eedf5ff7fd51ea3f57d775f518ddf5b683a3df7d637dbbebbb76edf5dbb7d7f57ffdfffb6e0f51eaebea3777d5baeb7dbbea03ed75b75f5ff5ad6bd756df5bdaedb475b46ed5ddbbb7aeef77bdf568e003e8e8eadf51babeadeaeba00f5d77dd7df56003ea3d1bbebd5d7518c7a3d77d1efba0f6bbaef7daebb5d6ea3b5f6dad7d5f6d35,
0x7bdafb580fbeafb6b631baebaebabfed5b63b6eaed01d6d1b1d631fbeadbeaebb6dff683add6deed7d5d7b5ba0fd5f57df57bd7bddedbfedf63abbeef7d5a0f6baf7d5fedbab5b27,
0x3c01d77df68ddaeebeaeb683f5ff7fdd5ad76beaed07dadffbfed68fab7b7bd777bef7d5a37db6b5b28,
0x1b80000ed5b5f6bafb7df6d6fd1d0747475d6ebfd756dff576d001d6d1babbb7bd777bbdefaba80ebedb5f56ed2f,
0x3c01f7d5f6d6eb5d6d06c1b757fdabaed7d5da0eb1bbbdeffab47d5bdbdebbbdf7beafb501bedb5f56ed2f,
0x1dae003abfdff576bab75d75affffbfffeab6dd7beb475b46fbfd7abbb7df7d7af6ef77bdf568ed7db6b5b2d,
0xed700001bb475de8fb5d6ea00fd7563badd5b76bfd5eb7fa8ebadffff57401fab68e83ad7afa8eafa8dd5d7dff560fabfeb577d5bafabb6d07febfed75daea3efadaffb6aeedddb7aeef77bdf568ed7db6b5b2d,
0x3c01f56beed75f56fd7d5b6ed1d6d1b7b7bd777bef7d5a37db6b5b2d]
def ordinary6 : List Nat := [0x4f5c06c7dabaefebfed7aa3d3fead7b5006eaeb7b5ff6a3add5b7dad8eb6b6fb5b7afffabbeb5fad07aea26efb57d5adad8f69d7b576d06b7aa0c7bded5eb5a7a7a7fd5af6a38fadaefeb5f7fd6bd7f680fbeaed6f518debd6bfeffaadd6ed1d06ff5ff6b7a8dbdbdebbbc7fd51dbeaea3afb575ebfffeab6f476b5ef7a8e8ebdefedbbdbef7d5a31f6ddaeadd30,
0x1e000027518f5faead7fdff576ffb747daeb7507ebab75bb4013dff5ff6baed751b7b7bd777bef7d5a37db6b5b2f,
0x76b800000dd7b476d1befbea3aed76dda3d76fadbefbebead07d75a00e8eda3ed475baf47475f56fabfd7fdff7fdab75ff575775efad001f7d5b463dfbf7efdfebfffebabbb7d7bebdf5ebdbbddef7d5d4076bedb5f56ed2f,
0xeb80fbeafedadbebaebad7fdab63feabaf001bb47bf6fbd7dad1d6d1bfef7d5776fbdbb7aeef77bdf568ed7db6b5b28,
0x1e0000ed1bac6e8375a3efa83a831ab77abeabed41ad6faebaefdbb1bbef7fd4768e80c7abbd1b8ff7dff5f7fdd7db5ff7fdd5803afb501dff57b7b51b1b751beddeddf6efbddfffeffffbfffeab6dda3fbfabb777bddfeffbdff7efedad1b7b7bd777bef7d5a37db6b5b37,
0x3c07df57f6d6dd75ddaffb56dbb47d6d1b7b7bd777bef7d5a37db6b5b2c,
0x1e003ed75da31fa3aeb7d751baf5f57683ada3b5bdbdebbbddef7d5a37db6b5b28,
0x1e00fb5dda03b1d06dadd75ba8ebead7aeadd6ed1d6d1b7b7bd777bef7d5a37db6b5b34,
0x3ffbffabdb41daba8ced7dfd5baf5ebab7ac0075fbfabed01b7418c6eaed6ea3d5d75afffb56e8ebada3b6d01d6d1bab8f77bd1daeb5d7dbaed777aeeddaf7f7bdff60edbaeed77d5bbf7dff6ffbd5a0f44fb5fad76b757ddbebab5b2d,
0xf0007bfeea00d603bed5d1d77afaba3f56f6d6f6a0375af7f7fd5d7db5d41daeb5b683ead1dad8ed6debdfd7fffdffff55d5d6ed001febef5776d7fbfeaebdef6d751b7b7bd777bef7d5a37db6b5b31,
0x3c07df57db5b1d1d68dd1aebabfed5b6ed1d6d1b7b7bd777bef7d5a37db6b5b2d,
0x3fb6b80fb5d6dfaead80e8e8dff575ed76d6eba0fabaebd6ebb6fb51d6d183a03daf51ea37d5bdbdbdabb57fdffb6eedd760e8003ffed5a9f5fd1ebebffeb5831f56d1d01f51b5d6ffaeb6efb776fb7bfef6eefbd7f7f5fd6fb71baeb76bbbdf568fb6db6bededbab5b34,
0x3fb6b803dad1d1befb4741df7df5f7defafab5fa03a3b1d8dd007ab063b46eef7affbff6add6e8fb5d7df575ddd47fdffff5dd7d5a376bfeadeb6f6f6ad76edd6ebbdfd7f6ef76f7bead1db5dedbab5b2d,
0x27d7efd5eae000398d75b5ffa8daefba38c1baebb5a275d7bbebebfabff7feabda803b07b5a37e8ffffffaafad5f5f6bedf77ddf747783d6def5beb8db7d36df7ebfebefbff7fdabff7feabdabbb1ebeb7aded1d775dbfeb76f5fda80fb5dadbf5d5b6ed1f5b46dedef5dde00000031c1b8098e0d6feaf537efeef7f7680003eed103e8f004f1b5ff8f7fddb78f7d7defbdafaa3f5efbfeb83c75fbbefbdad7dd3ef8f5b7dff06effbfeffba8ebd1d7afa3afbaf68ef57d5dd6bef6fef7f7fbbbadf7bdfdefeeffaaffd5b683d7f7fb6f5fdfedbbdbef7d5a31bed8d6edaeadd35,
0x1e00fb4076d7dabbad8fd756dbb475dad1b7b7bd777bef7d5a37db6b5b2e,
0x3c07df576b6fadaeb47d5aeba375d6bfed5b1ed76da3ada375776eef5ddeef7bead1d7db6b5b2f,
0xfedae000dd7575f7bbdf5075d06ee0efabedafaba8fb1b757fdff7fdff55baddaeed1d6d183ea3add6f5fd7f558ebdef56bb76ffb56dbbdfd7f6ef76f7bead1db5dedbab5b2e,
0x1e8003a03b5bb5ac6d7a83d75301ddf51d680f5d77c3d75daebfebfffbfffaa00000c00069bffffeffeabaddd01d7fbff7feffdad7680fb5d6deaf5d5b6ed1d6d1b7b1bb75b6c7d7d6db76dbaddbadbb6dd410db5b5db7d6ffbd6debfb5ef5ddf7aeef07b6fbf7bbdfead01b5f6fb6fab5b30,
0x1e3dbdbedf7bed0001bbb7d41f6baed751d7e8ebadf5d5badda27fbfffe809eeff5ff6bbd77fbfeaea36f6f7aeef7defab47768df6dad7d5f6d29,
0xed70000001d6bc7bb760c7683befefba83b18ddf7beadd7b7fd5d7d475b7aea3afd77fbfffeffbfffeabbfd5ad76beaed7beb4075b5daf6bdff5ff6baed7aba8fabeff5eaeedf7df5ebdbbddef7d5d4076bedb5f56ed2a,
0x1dae00003efabd1dda03b44ebbaff7da3d1ebaebb7bafaba803f5ffff7fffdd5d5d6ebdf5a09f56ff4000740075d6ed7fffbfed7dafefeb5d46fbfd7abbb7df7d7af6ef77bdf57fda80ed7db6bef56ed2e,
0x1d76b0007babadd75aedaeffabbafbef51bdddef8003eac6f5daeeedffd5fdfed40040c63af8f7df7dafed5d636e803f7ff5aea380fd6b7ad7daebad8c75db5bad7f57b6800fbeaed6ed6df5a3ac6ebad7fdab75a3b5ff5b5edef7abb680faaeb683ead7b6fb6b7db406e8376d6fadd803e8ebd4debdaf6d4f7d7fd6bb01ba3706edafd5f7fadb6eefafffbfabf7d6efbfafeddf7aeef07ff57adac7fd475d7fabd6d6ebed76f7bdefedeff5680c7d5f6fb6fab5b2d,
0xf00004f47df46eba83efa80df5d6ea00ef5ff6add6ed07fd7fdaebfedd775d46dedef5ddefbdf57501bedb5f56ed2a,
0x7803b6db6ebefbea3b5ebbd7dbedafa800fabd47e8c1dbabdefbea0dd1bafb575eb41f6edd5ff7fdff6a00dd769baeeffabad7db5f5768000003a003aed1d75fd57dada3ef56bdbdebbbddef7d5a37db6b5b35,
0xf001f6f7d5ff7fddb5b07a80ea0db5be80ffbfead1eb7d7fdabfed5bbeaf475bbafabb6d07fdbd6d1db5dabbb777aeef77bdf568ed7db6b5b2e,
0x1dffbffaba83aa718ee3b5db5b7df7d5aeb77407fd6bb4077beafbeaed7db5d6bad7bad7d75a37b476ba9effaffb51bad76beaed0001da3d5b4013d7507ad75efadaefd5d5d00741d475007ad7d6d7d5d5d6f55d6d1f56bd8eba3aebbb7eaf5ebedff5aedddbd7f6bdbdf7aeef75d77abaf6df7bdeef7fab406df6fb6fab5b35,
0x1ffdadfff6b6f5ebbd6003fb5daed6fd1b6faeadb1da03ada369eef7a3b6f5ef5debdfdef7fd8efefbfedff7ab41e83ffefffab58feaed6fbbebab5b29,
0x7f6d7001f6befabafbea03ef51d46e83ddf1effa8ffb68f7fdf6fbefad751ba36dc777d4007f57beae83df56dfb5d1f406dd7e3eeddf7f5ff6aeae8ebb5d07afafb5db751f5adddef7fdff6ffbdd7f7ab46ffffb6eac0001f56df41e0dd6beadd07756faf6aea3ab1beb621db756ba3b6dbabc75d076b756d7daeedfab7b7d8dd77aefaf56f7beadbdef7ababb6edff6b58d1bea030dd6eb7d5f7ab6f5eddddfafeddefb5baf7bead1db5dedbab5b2f,
0x1b803feffaadf6b777eafa83efabadbf5ff6adbfeaeda00ef475b46eaeedef5ddeef7bead1d7db6b5b33,
0x7f6d7001f7d5da3bbb007475803d75efabe83ad1efafb7aeededddfb768f51d756badb76ea3aebbbaebd75d77affb51baf5f51ff51badd7575d7b575bba83ea7deeddfffebbfd7fdffff55ff57a8ed007507be83adf5f50063f51d07df7d440dd78f7d7df5f57b5babaddebf55aedbdef56bb763da3ed5b7bdfd7f6ef76f7bead1db5dedbab5b2f,
0x7803a3b76d6ddefbea375d775f6f7d5f5075ded6bd01d1d76bad1b1b75debfeffbfed5f575bb4001bdebfe3fdff7fdff6ffc7fbfebfabed7d5f51b7b7bd777bef7d5a37db6b5b2f,
0x1e003efabedad83fd75faebabfed5bbeaf5f57683ada3b6babdbdebbbddef7d5a37db6b5b29,
0x7fff7fff56fffffbffab6b774075da03efabb5bad7d75affb575d6bb41d6ffffb568fab7b1b1ade0f5d1ebaeb77d5dedebfb5edefbd777b6b6bdb7dfbddeff5680defb6fab5b28,
0x1e03ed75badf5aeafb57aeaed76beaed007faf55d6d1f56bdbdebbbddef7d5a37db6b5b2a,
0x3eb6803077fd6ffd7a8f5edf777fd7513e80273bf5ffff5ffff5ac018fab68dd603febfeb5d7afbf75d5fefeffb7d75f51b77bdfdf6bfffef5bdebefb5ebb5bd63eb7fb7a00ffbfeafdbdf57568675d7fffdffff55b1bfffd5ed1db683c7beaf51dada37571f51efab7dbac746fabd5efb7bd07fffa803776bddbbb7d7beaeef5ddbbbefabd77f7fb7bfec1d7577abdf7bfedff7ab46faba0f407a0fab7476d7d5f76faead7d5f6d2f,
0xf7b5f6b137580fb5d6dfaeadb1ed01d6d1b7dfb5af76ffb5beb7deb6f7af7bb7fdbec7beef7d5f6a03ab5ed6ff6dd5f56ed28,
0x76b8f46f5a00035d75d776fa8fbeaed6deb401fbe8f6faea0fbe8f6faea3eae375d6bfed5d6bb5f575efad01d6f5effaffb5d76bb5d7fab5d47d5ff5eaeedf7df5ebbbddef7d5d4076bedb5f56ed32,
0x783eb5bbdf7da000ef7d47df5758fbfeea003b68eeb46dd7a03feaed75d75affb51f576d7d76beaed01daebff57fdff6f57fdff5d75daef51dbdbad6f6f7aeef77bdf568fdab6d768df6dad7d5f6d35,
0xf001f7d5f6d6c137d58c063abadd741d475efaeafbdb6bb5d75f6affb56377fabb683ada0dbdbdebbbddef7d5a37db6b5b31,
0xf7b5f6b01f7d5d6eb7d6bd7affb576bb5f51ed0001f5f55ed6f5aff5aeb68fab5defdad7bb7fdafabeb77beeb6f7af7bb7fdbec7beef7d5a0ffab6bdadfedbab5b34]
def ordinary7 : List Nat := [0x7f6d701d7daebad6ebd1bdf5d5bac63eaf5bbb4747fbfffebab7a8c07b47a3aedef7ab5dbb7aeb777bfafeddeedef7d5a3b6bedbab5b2b,
0xf01f6badbf6af5d5b6ed1d6d1b7b7bd777bef7d5a37db6b5b2a,
0xf1f401d1befbf7ddf7fabbdfb7d5ff6ad0f747636bbaeaffffbfffeab6dda3b5b46dedef5ddefbdf5680d800000376bdadaebb400076d06dd401ba8ed1b77c0075d7501b75b5eb1bdc1da0f71bddebf4756d8df6dad7d5f6d30,
0x1ffdffd6ebffefeb75d5ef68df6beda0e3db6bd000075d76aed1b58df7ed7dabda03ed75b7ebab6c7b4075b46df7ad7bb7fdac1efa8d001f50183abbadfbd5a3aeb76df5d0180dd7ab6ebefbafb5f68383df57763adb6faebd7debed7dbbb7aeefbdfdafbd5ff6ac768ddea3dbed777b7bddbfedfadf7adbdebdeedff6fb7680f6bdbebed5efba7beef7bdf77fabed4001b5ed1baffb7fdb7fdbd5deaeaed30,
0x3c07df576b6f575d6bfed5b6ed1d6d1b7b7bd777bef7d5a37db6b5b2d,
0x1dae00003bdf51f7d5dadf5a03efabbeb5809baf463a3ed75aebaeb5d5d68ed7fd5debdf5a03fedd75da37f7fd5b41f57ffd7abbb7df7d7aeef77bdf568ed7db6b5b32,
0x783af5eb7f7b5f4007db46bed0075ddadeb1dafa375f6d7ed47e8ff7fd757abadda3bd7404f7fd7fdff5d5f57a8dbdbdebbbdf7bead007a3bea36df7eb56d8df6dad7d5f6d35,
0x1e03aebafbbeaed7d5beddb5f7fdd5b6ed1d6d1b7b7bd777bef7d5a37db6b5b2b,
0x76b8dbbb400076f7d47df576b6803b6803b68fa3ebd6bebad7fdab75baf7d68dfeffaebaed68dff5eaeedf7df5ebbbddef7d5d4076bedb5f56ed2b,
0x27f5af5b80ee8efb6d7800307dab7d5f7aba8ed5dd6eeef7f6d00001f5b5f7efea03ed075fdfd46ed7f6d7a8030183838f75d7d1ebbb41c6b59f56bf77ffafffb57abb7707beb5d75db76ebfeadd7d5da000e8fbeab1d6027bfebfedd77a034f5027bfebfedd5ef7d5ed47df7b7ad75776f7aeef07bda0f577689d6bb5bb5ed6dfdedf6ef7bead18f6d75ed6fb6edaeadd2f,
0xf7b5f6b001f7d5dadbebad756d8fadefad01d6d1bfebd401f51deafab6f6bef5afaefadbfed18fae3bbafaddebefb7af7bbdb7fdbec75df77bead1daddaef5fedbab5b2a,
0x1e0003741d6db6b7476fddefeffa8ddaeebfef560fb6800feffbed7d575f6adb5efffeffffbfffeffffaadb768fed6d1b7b7bd777bef7d5a37db6b5b33,
0x40031375eef7affffb5ddb1bfeffab7bd477540001d75f57e83d7ab89b7dd00075eb6ea3a03aeb41d754ddd68f53bafdd0001daee8ddf7d5fdeb5efbddbfafe80ddaeaedf56daffffdffffaa3be8ed6f7d746ed7577b7dfeaebaeed7eabd7b5c01fdbadaee8fedd6d1bf5feffdadff6b6eaf83ed013db7eaf43f7afb54f7fed7fd407d68ddff77b5f57776f01c7b7f5f7f547d7dfd7506dddebbdfdf7f5f575a3edd5feffdac04dd3ebaff7bd7fbff6bfea3fdff7dadbdfdbfbd40001f76fbefa8eadefbefa8f6faeed7d5d40063a0e89e83eed7fdff7fdab7dff57afabb4004f7fdff6ffbd7daed751f6daeaeedef5dde031e9efdfbf6adefa8dbfd401af1d77deb6ded6fa8ebbeed6f6bf6bef7f7fbdf5f7b77bdf568c07475ebb7beaddf6bd7b7dfb56fb6f756f5ff6b5d5b32,
0xdc0001c1d18dd4dbd0007df51f6bada0fead1dfab44f5da36bd7563a3b5d7fffabfeb6d0001dfffeaebfeadd1ff57afa8d6fb5f6aedeedefd5e3daf507fdbaebad06eaeedef5ddeef7bead1d7db6b5b34,
0x780ebfdff57df5edf5757d50fb57d07afad7fffdffff55f575bb41ffff7fffdbd5dadf51b7b7bd777bef7d5a37db6b5b2a,
0x780003efabac6003aeb5ebfed463aeafd5ebef576d0075b4001f577abbeb6babdbdebbbddef7d5a37db6b5b2a,
0xf0001ebefa8dbed75dad01d1d13d6ebd1d76edd77aeadf7fd5ebeaed01febfedff5d7d7fdaea3b6babdbdebbbddef7d5a37db6b5b2e,
0x3efbf57dbeed06b8e8e8034ebbeafb7abc1fbdf57fdefad6faffbfed5dbd6eb77b4001daf6da276a76bdb68d6f5d5c6d76b69eadbded7fd5afd6bafb7bedbefaffaffadff5fff5fd5f5beed7d5bd6deb7b7b57da0000df51e9efa37fdaebdbdf7d4060380c6cdefbeaffbfeefaed7d5833d8f6d7fdff7fdab6dda3efab68dbd83edbeadedb5d000707fffdffff77df6df7ab5edb5d75beaded6f836ebaebaeef7ac1ffffffff6deaebeadefb6b77bfa003a3ae826375f7dd40e3b777abfedbb5eaebed5da3fffeffaffffb5dd6eafb5f57fffdb6eadbbaed7afffb41fefeab7b6f57bb68f7600dfafb5f6defb5a189beebedd77ab6f7abdfb5ffaafefebbbd77af7def7aeef4f7d5edded6d8e76bdb7ef7b5777efbef7d5deb7afeddfbeffbf5680c63a3afab7adedbbd5efbbedbef7ab5b2d,
0xf001d75ae9f5dff7fdff51dbd6ef77beafabd410d3aebfffeffffbfffeffffaadd6ed1f7d40007b58087add831b8dddefe6eef7ff831bbb9bbbf77fffffffaeffff7fffffffdffff7fffffffd56f51b7b7bd777bef7d5a37db6b5b2c,
0x77dd5f57ddafaffeffeaeddbffefeaf7d7dd7aeb7ac01fdaeb6fd756ddaf68edb40636375d6a6f6d1d6d1bab837b6bdf6f7a0e8eb75ef6bbdf7d5ddebbbdf6bdfdef7fd8ffab6eb5dfbeffb7fdead07a0375b41c7476ed6ddeafabeedbab5b2a,
0x7bdafb5800000eba836b76ed1db77bbea0debefb47df576b7507dbb6bfed5bac75da03bbfd7fdaebb5d46d9edf5d5eedff683bd6ddedd07bb6faebaf7af7bbdb7fdbec7beef7d5a376bdafb5fedbab5b2d,
0x3bb7af5deb007f6badbf5d5b63b419eb6b49b7b6da3ada36935bdb6d7bef46edd7af7aef5efef7bfec77f7dff6ffbd5a0f475db6b7ddbab5b28,
0x1b80003a3ebad7e800fb5ea3df5f6aeb60e37aeac6effff576d0001e8fd5d77af541d75a0dd5ddbdebbbddef7d5a37db6b5b2c,
0x43fb1dda777bd7afdfaafef56f5b80f5dbf7bfb680e80e8363777eafbeafedaed6b3bb1ddb50efabfd5d5effbeffaebaf7fdf7fd75f6bedebfed5ba3edade36faebedf6d6f6bb6d1f47ac6eb7d6f5ff6ffaeaffabd46eaeedef5dde0f7b47aebaeb7f7b7dbbdefab463bb7dbbeadf6ddb5d5b33,
0x3ffffefffffabdffffff6bdf576bba0003a3aef5001da3a3aedef7abeaed001f6badbf5d5b6fb5efad1d6d1bfeff5eaeec1d7583beb7a00dd075d60efadebefb75efbed7ba3ba27bedf57d77df7dbd7f6bdebbbf7dbd777bad75bad7b6fbdef77bfd5a03b47af5f6fb6fab5b29,
0x1e03bd6fbf575adfaffdd5b6ed1d6d1b7b7bd777bef7d5a37db6b5b2d,
0x7ffbffd5effbffeff57bebd7adbd600fbeaed6df5d6bab6c76827537b475b46d37b5eef7a3da37afbed7bd77df6bdfdef7fd8eb6fefbfedff7ab41e83d07adbb6b7ddbab5b28,
0x3d6ee800eebea3a38eebbfd5b0075fdff7daebb76df75f560df5637affffbfffeeadb768fb5b46deddac76b60eddac76b6f7bef5bdbdf7aeef7adedf7ef7dfead01bfb6fab5b2a,
0xf1def7dd001f7d4775ddeaeb1d41da36baeb5ff6a37d5ebeaed075b475bdbdebbbddef7d5a0dd746fb6d6beaed2a,
0x780fb5d63bebaf57aea3bafbeafabb401bfdff563add1ff56bdbdebbbddef7d5a37db6b5b2b,
0x1e00f406ebaeb7d9dbef75bfffd47775375eeff57dfeffaffffbfffea8f51000c0e8f40183d701bb1ebb06eddebb376ef7affffffffbfffffffea8df5f57683fffffffedd4018ddb6edb4eef86376dbb6dfbfc6f6f6ffffffff5ffffffff7fffffffd57d5ea3b5bdbdebbbddef7d5a37db6b5b2f,
0xf01f6badbf5d5b6ed1d6d1b7b7bd777bef7d5a37db6b5b28,
0x3ded7dac01f6beaebb5d6c7ebab6c7b4075d68dbeb5eedff6bbbb7bd7bddbfedf63df77bead1af6bfedbab5b2a,
0x7803bb5feffabadeffbbebdbeaeafaa137dd0001eed1beeb5ffff7fffd57d5d75d7b5db683fffeffffb7abb5bea375776eef5ddeef7bead1d7db6b5b2f,
0x3ded7dac77bdffeaffab1df51803efbab75f57d5deae83abdfda003eadbe83ed75b7fdff75637aeadbfea3db4001f5f57ad1d6d1babeff5af76ffb5ebfeb7dfeb6f7af7bb7fdbec7beef7d5d407d5bd5ed6ff6dd5f56ed2c,
0xfffadbffb776af7ff7ff7ff7ff56f5ffdfff7f7f56ebd7b47bd6000003d680df756f41f54ed77b5d6fbfbfea3ebef7d5ff7fd756878f5da3a09d75b0746ebbbdadebdb6f8275d6b6defdbbd6b7ddefdbb7fb7faffffbfffeab758ed01d18fafc1daebaf6fafbd5fdfd7f6ac75ef7a8ffffb776bead1b49f4778eefafbd5fdfd7f6addeaeb71f5baff5efaead7d5d7ef7a0301b8eebb56dba3abb5d7af7aeeb6f5eddfdfeff7bdf7fb04ffffad75af5beb7bfef7fdbfef5683da031ed6fbedbab5b31,
0x18ebadeb5c001275a09d6bd5dfbdfdb407dabfdff5775efabab433abaffffbfffeab6ebdaeda3b5b46ed5ddbdbd77783f68faf5eb7f7b7dbbdefab476bed6fb638f5b6db5d5b28,
0xed7000007bfeba800ebeffaffb5d7fbfebac4df7fdff6ffbd77680f40075da37fdffff5bb683eb76fb6f4076fbedf57df5475ad6b7575d6bfeffa36ebfeffaedddbbbbbffea00031f6f46ddd1f6beaefaebd7bb5feffa80e8f5ed075d6faea03d6badbdf4776ef5f6a0f5f7d5f6ddb5ff7ab007de8debeabaffff7fffdffff7fffd56000ddf68000e80eddddaeff7fd77bf77faffbfeab7fd5f5efad07df576b41bffebd5ddbefb7aeef77bdf568ed7db6b5b35,
0x1e03efabb5b75d7f5fd6bfed5b6ed1d6d1b7b7bd777bef7d5a37db6b5b2b,
0x1e26d49b5ebfb4075beebadbf5f56dbb475b46dedef5ddefbdf57501bedb5f56ed28]
def ordinary8 : List Nat := [0xdc01d7da0eddf575d757f5d7bebab75daf6bb68eb68ddabbb7b7aeef77bdf568ed7db6b5b28,
0x780037fd7f7fd41035ff56dadefaf6fa836bb6d6dd7fdbef7fd751a21fa3f5a000009e800027a3fea000c7a3feba8068dd1ff5d7affffbfffea8dd5ebeaed01d6ff5feffffaffffb76beaea3b5bdbdebbbddef7d5a37db6b5b37,
0x3d6ee803ef5a03edd75dbbaea3fedd5dad1b7bf7ef5ad803feffa8dd1c6eb5dbdf575621d53d7fffdffff55b6ed1daeb46deddda03a0eb7fd5ff5b5b7b776f7f6ddefbd777bdedf7ef7dfead01bfb6fab5b29,
0x1da0f6eb6eadbf50001fd5d0775d1dd6ebc7bbb77ee80eb5dba800f475f7ffa03ad76d001e8ebefff47d1daeb7efdebffea3bb5ffafd7faff407a0f5f6bbd7fffdffff55d5e3b57d6b7d5eb6eedddf5fd570001dbaebdbfbefeafeadd76dfeaeaffadaf7a83b6ff5757fd6d75f7df51d1d7d77add5efbefbf7df7f7dffefebffed4000007dab1dd6da3adddf51f5d6ef7df501d1b76bb5defbefafab7debbd7d501b60eb68037df6a09d6b5bad6b75b7df6fa3df6bec06fb5f6fb6e8037df6bf5fafb5bedbbbdebfeffbfeffaadd6ebbb47fdbbafab4600ed76b1d1f5f7df5638e0dddb77ab6bbfd5aeddbb5babadf7f5fdbbc001d1d7b6b1d1db5babbdfb6803adf5ebd768ebadbbbd75b777afeafffbfff6ddeddbdefab476d07fd5ad7af6d1ebaef68dd5d5bb757d5d1d6bafaeafb63bbaed75b5d5b39,
0x1e003df7da3b5f7b7df7d7d5addbdabd007474600ed01d47faffbff6add6ed1ff6eebead1b7b7bd777bef7d5a37db6b5b2d,
0x3c07df576b631baeb5d5b6ed1d6d1b7b7bd777bef7d5a37db6b5b29,
0x1e000ddbbaefafdd47daeb1b6ebabeba83b5faea3ad76d7d5da0027bfebfed75da3fed6ba8fab7b7bd777bef7d5a37db6b5b30,
0x1b803afff7ffd477beaeebbffbffeb5a301ba3aeb4000007da8fb6d0007ad7f6d4006eb76db406368c1f568ffad6d7d57d5df6d07406f6a3f6b0e8defababf6bf5ffffff7fffffd56ebaf6bb68eaffff7fffd7fffdbb5f568ddabbb7b7aeef77bdf568ed7db6b5b33,
0xf007daf5418c01d06003d4076d76c18debfb4007daeb63f5d5bbfeaeda0eb683eaeeb6d7a36f6f7aeef77bdf57501bedb5f56ed2f,
0x6e003ea0003beefafb577dfdff5ff6b47477d68c6ebad751d803b7ad06ebaea3d5feeaff757abbbef7f6d7ed7dafa035feffabb7beaeaddac0757475d6bfffeffffaadbaf6bb68ed6d1bb5776f6f5ddeef7bead07dadbb1dafb6d6beaed35,
0x3b5c01f5dad7475d5dd7df576bb5b7fdb57d6b7dd7d6fbafaa35ac6fbaef7d77bebaef5ff6adbbda3aeddba8eb68c1d7dd7b5d5890eadafbfeaeaedd8ebaf5bbdfd7f6ef76f7bead1db5dedbab5b31,
0xf01f6badbf5d5b6ed1d6d1b7b7bd777bef7d5a37db6b5b28,
0x3ed7dac077beafb756dc01dfd0077f5fdabfed5b63da03ada36ebddbfed007a3ddc6efbfaefdfdfdbbf7f7f6fabfebebaebbb7bd7bddbfedf63df77bead1f6bfedbab5b2c,
0x37006d1bed1baebefbb5eafd01318ff1feffaeadd7b5ed76d1ff7bee800278ffe83fc04f7fc04f7fdff63fdffb7d5f57a8ddabbb7b7aeef77bdf568ed7db6b5b2c,
0x3b5c07deafffaafa03baeb5de6ebb77eed6effbfd4746edeaeb76f7b7deaffffb57fd5beb5d0750dd7fffffffdffffffff55daed7d5d7beb41eeff7fbfffeab76b68fabfebd5ddbefb7aeef77bdf568ed7db6b5b34,
0x3b5c06f5f5aebd6ef7407daeed75d6c7ebab6df7d68ebad1bfebd5ddbefb7aeef77bdf568ed7db6b5b2b,
0xf7af5deb007bef7fd5dbdf5756861baffffbfffeab6c7683a38e0e0003ffed5aebabaf6b6bbfd476b68da70747adadafabdf7a3b58ed6debdebbd7bef7fd8efefbfedff7ab41e8f6b7ddbab5b34,
0x3706def7abbd583eedefd469b7b7bdbdef51baefeadebfb4007af5bafa83feffabaddf5aeadefa83ef56fab7ad7fffdffff55daed7fd5db406faef6eaf6ea0ffb56eb68fababbb7bd777bbdefaba80ebedb5f56ed2e,
0x7addd0075dd6fafeaeaedef6affad6c01efbed7513d7fabbafab07bfdb57affbfeeadb768fb5b46deded7fdff56ed77b7bfb6ef7debbbdef6fbf7beff5680ddfb6fab5b2c,
0x1e00fbea3efaf7d7d47adebdeaed6fbfba83dafad1301baeb5ff6afabadda0f7abadf51b7b7bd777bef7d5a37db6b5b31,
0x3c1db7df563bdbfefabd5e0ffd5de8ed75fbaf56eed7f6a03ed75b71bd756dbb475b46dedef5ddefbdf57501bedb5f56ed29,
0x7bd7aef5800ffad1377fdbfdff577beafab434ebaffffbfffeffffbfffeab6c7683ac481d01dbba9dd78ebbeaed7fd475b46d207477bdaefd76b7bef475bd6debdebbd7bef7fd8efefbfedff7ab41eabd1eb7ddbab5b31,
0x3fb68fdb5fdb5f7f5ae000ffbffeebfab5dfbfaba31daed7b47afaddbefdbbea0ffbffefffd5fd5aebeefeaebbda3adfb76bfabb77ff7f7ffdb407daeb6fd756dbda03df5fb57777d5daebb76ea3ada37d7d5d475893ebed75da0f1f6b7baeb6fdbab6f6ffabb576edf6b75d7aedafb7b7f5fdbbc07def7fd5ded6fbda00f5d75bfafebfabffefffdb7dbb7bdf568eda0eed6b7dfb5f6afb7beb6bbdb06ddaebadd5d5b30,
0x780ffbfeaeb75faffffbfffeabaeb7683add1b7b7bd777bef7d5a37db6b5b28,
0x7800ffbfeaeedefabab0430dd7fffdffff55baf5f57683b5b476babdbdebbbddef7d5a37db6b5b28,
0x1e0fb5f6bc1ddfed1dd7debfb500063a377dd1d077d477577d5d7b5df77daea3f40189e0ddff5d7fdd7bfebeac060fd46eb757aebfeaeda0ffb775f56bae8febed46dedef5ddeef7beaea3ab1bedb5f56ed31,
0x78003ebeaddd5dda0fabaeddbdefabefa800031bfdff57fdab7d76befad60febeb5dabebbbf7d075baffb076b75d7fdbedbedfebfed5beffabd1d76edf576da0ffb775f568fb6d75776eef5ddeef7bead1d7db6b5b32,
0x3c077fbfeaeb6fd7fffdffff55b6ed1d6d1b7b7bd777bef7d5a37db6b5b29,
0x3b5c07475f5bb1f6aedef575bd7eb7dfeb7d6debfb500006ffdffaaf1bbebfed5befda803ad1f51baebbeebf5a3edd475adf5b5f56bfebeb5bbbbffd40001efbedd5b7debf7507da3abb5d75ba803d1f57daf57aeadd6ebdb40758db7fd7fdaebb775d46ffbfd7abbb7df6f5ddeef7beaea0c76bedb5f56ed2d,
0x1b803feffabbdf57518861baffffbfffea8df5dddbeaedb41dada3aed5ddbbb7aeef77bdf568ed7db6b5b29,
0x1e3e800fb5bbb7d5d63475faea36f5f57683ada3adedef5ddefbdf568ec6fb6d6beaed2c,
0x76b80e8f7d5fdfd5dafb7beed6f5f5f5a03001be83d7d63aefafb7dbaef5fff6adb75dda3bd07aebdf5f6efb776ffaffb7fdbab68c7ac6eed7eb6a7d76bfead76edd60dd6b75befebfb77bb7bdf568ed7db6b5b2a,
0x1dae0000000eb5f6b4076f7ed5d00007fd5f5e80003feafaf47768f7df6bfda80f6b77d47d75beaffd57d1f5d7df51f5aedd6ed740077dd6dd75d6efeb40780db6beaed7d6b6ebb5ff577af7d680eaebaeb471dd7dade8ebac7badbeba8fabffebd5ddbefb7aeef77bdf568ed7db6b5b35,
0x1e3e80fbeaed6df7aef5abfed5b1ebdaeda3ada375776f7aeef77bdf568ec6fb6d6beaed28,
0x1fbf57ff7ff563fffeb58fb7abffefeaddef7df7d775db7ac007da3ddbeaeb7abafd757abac6f5b5eed04f4f7ed7fd475dada3007475f5bd63bb5d4f6bfead7db077ed6f7def7a0f501ff5e80e3b5ddaeff5dfeb5fd5eadd6df6b6faf1efbaf7de8eb758d7a3db77bdf7df5fdbefb5efbd7f5dfff7ffedeffb1b6ddb7efbfedff7ab413d51bba3b76b6baebed7ddbebab5b2b,
0x76b800fbeaed6c063aebad7fdab75ebeaed77683ada3b41f57d5bdd5f7e03b6bedb53dafbfd5d5dbb7dac04f7d6ef7f5fdbbddbdefab476d7db6b5b2d,
0x3c07daeb6faeb5d5b6ed1d6d1b7b7bd777bef7d5a37db6b5b28,
0x1f6bac001e89fbe3dfefaeb75ff7fed77dd47df576b751d1d7a31b7aebd6bfed5badf7beaf6803aebaebadbfebfed75daea36ebddbfed7db775aebbb7bd7bddbfedf6fabdf77bead1f6bfedbab5b2b,
0x3c01ebfdff54e83b5aeb5f7d4768dac1d6befaa3b75775776beddaea0e0375d683bed47475d5babfd75feffaeadd6ed1ff6eebead1b7b7bd777bef7d5a37db6b5b32,
0x1eb6bb1dafbdbeac01d75ff5ed776d7fdfff51f57ebb7d5daebbf7777eefbf5df7dfeaf56ee803a000277740741baddfe021c19eff8ff7fdff5746baba3b5de3bc0768f7d5f7fabad800faeb7df68813c7faa7afbeaed4f5f6bbafaba03f5ff7fdd5d75bb41fdaed6d1b7b7aef7d5bdeb7defedbbdf7aeef7bdbefdefbfd5a0307afb5adfb6fab5b2c]
def ordinary9 : List Nat := [0x1e000eb1d6ed75afbea3b5f7d6bd5fd7d6803bd5b1ed1ff47fd75badfd7fdab75d7b5db47fdffff5dd7475d7afd7faffbfffebb5f57a8dd5ddbdebbbddef7d5a37db6b5b2f,
0x1dae0ed75deba03bea0ef5beefabb5b6ebaeb5ffbab6ffabebdf5a0003b75d768fbea3eb5dbbd68ed76ddd76d777f563eaeaeddb1d6eb6fabebdf5adbb7d75d76a3ada37fffd7abbb7df7d7af6ef77bdf568ed7db6b5b31,
0xf01f6badbf5d5b6ed1d6d1b7b7bd777bef7d5a37db6b5b28,
0xf7af5deb007df576b6f5ddaeadb1da03f5beb7bf6bdfb5ff547d6eeb68dbf6bdfb5af7debd7dfd5df6b6f5ef5debdf7bfec77f7dff6ffbd5a09bd1eb7ddbab5b2b,
0x371f7a03efabb5b7f5f5affb56df6bb68eb68ddabbb7bd777bbdefab476db1dafb6d6beaed28,
0x3c07daeb6ef5d5b6ed1d6d1b7b7bd777bef7d5a37db6b5b2b,
0x75c7d0006efbdff51bbbf6fbd5ac10ceebfffeffffaadf7fd5eb803d1f6ee7db5bbebfffeaeddf7add5dadddbeaedb41dada3b6bb5776eedebbbddef7d5a3b1dafb6d6beaed2f,
0x3c07fdb5afb475f6d7d5f51f577d7b56da3689effaeafabadda0ffbfedef7abfeddd7d5f51b7b7bd777bef7d5a37db6b5b2f,
0x1dae00fd76eafed1d7f6d6faeb401ddbefa83d1f41e8fa03badbebad80df5d6f6fb7ebab75d7b5f6b6eddb47fdbbafab469de7b5f7fd5d5dbb7ae8f6b7dfd7f6ef76f7bead1db5dedbab5b30,
0x3c07df576b6f5f5f5affb56dbb47d6d1b7b7bd777bef7d5a37db6b5b2a,
0x3c07df575b7ebfed5b6ed1d6d1b7b7bd777bef7d5a37db6b5b28,
0x780fb5d6eb8debabaeb7683add1b7b7bd777bef7d5a37db6b5b29,
0x780fbeaed6dfd7d6bfed5b6ed1d6d1b7b7bd777bef7d5a37db6b5b28,
0x3ed6c0004ebadff1bfdff5006fa037da3df5ed77beafab10ea9d75ffff7fffdffff7fffd56db7d7f5ebfeb7d5b7b4076bad1b75eedff6b75edef5ef76ffb7dbbdf77bead1f6bfedbab5b2c,
0x78fa003fbfabb5b01301baeb5fff6add7afabb41d6d1daeaf6f7aeef77bdf568ec6fb6d6beaed2b,
0xf006d77bb5f7d476bedadebebeb41beed75f47d75baff5ff6add6ed1ff6eebead1b7b7bd777bef7d5a37db6b5b2c,
0x1e0037683a3b1dbbdfdff7fd47aebbafdfeeffbfeffafab407eb5dac0758e3b063b1dd7a03d06eb5daf076bab8ee3bfffaffffbfffeffffbfffeab76eaebfeaed07fdffb7df6bead1fafad6fafbd7da8dbdbdebbbddef7d5a37db6b5b33,
0x4f7bdb5c007d68eb5ed01d747dd6d1b6ed1bbaf6bfbfdfef680fb5d6dfaeadb768eb68dbdbdebbbc400ff5d18c6dff683a3addbdededd7fdbedf7bead180eada003aebdabb13ad6ebd7db1fd7beb6b5b28,
0x75dadee800edd1efabeefabad7fd41b5bdd1d5daed1fa0f6bb5ac1fa3f5ebdf7f5ffdffd57ab007bd68ef747ffea3bd407daef5a0f47aebadba00ed1da0ed1da9dfbff7feffdaffabad80fb5d6dfaeadb768eb68dbdbd77fdadf7bfb6ef7debbbdfb7dfbdf7fab40626d6dfb6fab5b2d,
0x780c043ae8ddf7bfea3777edf57fdff5ad0c3ae83a3b79dbeadf8dfffebfffeffffaadb768ed6d1b7b7bd777bef7d5a37db6b5b2b,
0x3c0077fb51f57daebafb6bd5fa3ebfbfebab75bb47fd7fdbfa000d8ebd1d7fd40751ed7013dff5ff5ff6f75ff57b51b7b7bd777bef7d5a37db6b5b31,
0xfb5b075ebaf1bdef57d7defeff6fa803ed76dd5d6ebadb47ebabed6d75beb7aded0075d0075f5eb68dbaf76ffb5b7b7bd7bddbfedddadefbbdf57501b5db58fb5ff6dd5f56ed2b,
0x1dae3e803ebd0001f58ebea00f47d75ff51deb7aebf5ff5ff5adebeafabefa800000ddaf7d7d58eb5f6bdafabeb5a3ab6f7d4751f5afad75b7b5dafb6befeea00c18e8fab1d5ebd6bf77bdff5ff6afabaedaf6baddbb68ed6bfeffb7bdeaffb7afabea37dbad63800ed1ddb5f7d56806dd77af57d5bf575d6eb5ed7dff57576eddad6ebaed7b5befebfb77bb7bdf568ec76d77b6d6beaed36,
0xf01f7d5d6dc6db5d5b6ed1d6d1b7b7bd777bef7d5a37db6b5b2b,
0x1e03efabb5b1f563abd7ad7fdab6dda3affbdf56d1b7b7bd777bef7d5a37db6b5b2b,
0xdc01f6bac63f5d46fa000e8ed07af5d7d6beffabd0744f5ff577d5db7bb777d5db683ada3affffb6aeedef5ddeef7bead1d7db6b5b29,
0x1980009d75dfa8ea3ea00038df6b7f47518fab7fefaebeffeaefa80fd18ffeaf5dad75bbb7680f5bfafff56fffbffffeeb7fffffdadbd5fdfdda0f47b1beef51d5fbafdefd5efdd5b5ba0ebeb7d6da0000eb075a76eb6efbaba80dbdffd5d740758edd6dffad6fb5b6bfff5b6ef7a000c7afb5d76b1faffbfebab1d6eb7fd41f5f5b6dd5db5d5f5b76803ada3ae8dbf56faeaea1a7affab6fb575dddb7fdafafb5bd7d7dac75b6d7adde00eedad6d75df1bdf1bdfb5ff54ff75bdf56b80eb1b77fd5ebeaeeefeeefbdfdbffef5fdfddf743ad1b6bb5b6fabaeb75feaeeebbbb7bd7f7f77f6dff6eef5bbd7013b7bf6fbd3bb7adaeefbbdfdef7fab407bb41deb75b6d6ffb76dbdfb6fab5b30,
0x1e3e80fbeaeb6fd7fdab6dda3ada36f6f7aeef7defab476c6fb6d6beaed29,
0x7dad80fb5d6dfaeadb75ed01d6d1b75eedff68dbdbdebdeedff6eebdf77bead1f6bfedbab5b28,
0x3c7d0007f6afaba027fd6f7d47df576b60febeb5ff6add7afabb41d6d1daeaf6f7aeef77bdf568ec6fb6d6beaed2e,
0xf001d463df7da31baebbafbefb7d5a0dd6d7ae8e89e3fdff5ff7fdd5badda3fef7df6bead1b7b7bd777bef7d5a37db6b5b2f,
0x75d1f5ffdffd5daf563bbbf7efd5b7406f68ded7feb6d803ed76daeb75d6fd7575d6ed075d746dedebbbef7f6ddefbd777bf6fbf7beff5680ddadfb6fab5b2b,
0x1e3e80fbeaed6df6b1bbb5ff6adb768ebb5b46dedef5ddefbdf568ec6fb6d6beaed2b,
0x3c07df576b600dd5f6bed7aea3ed5d75affb56dbb47d6d1b7b7bd777bef7d5a37db6b5b36,
0x3c7d01f6badbadaebad756dbb475b46dedef5ddefbdf568ec6fb6d6beaed2e,
0x3b5c1da03df7da375d775f560fd7fdff756dbeda3ed6d1bfebd5ddbefb7aeef77bdf568ed7db6b5b28,
0x76b83a0fbeaed6df5d6bab6df6d1d6d1bfebd5ddbefb7aeef77bdf568ed7db6b5b29,
0x1ef5ebeb007f7f575beafbb5fff6afabac768fbfd68fbd5d6fa8dbf5af7debaebbb7af7aef5efbdff63bfbeffb7fdead1d6f6af5f7ddbab5b28,
0x7dad800fa89effbfeffa83746ebb7bbdf57d583eb583d53aebfffeffffbfffeffffaadb76d7b407df56d1b75eedff6bf575edef5ef76ffb776bdf77bead1f6bfedbab5b2f,
0x4ed706df6b60ebdaedaebd7adfded00060fadbaeb1efbed6b75ac6eed741f6baf5defaeb777d75f7df6fbeadfb57a37440ebbb06efa8ffedf6d6c000768ed77d5baf46ff7bbdeffa0c6df7dbfeffdab6dda3febbfaffffab46dedef5dde2776f7b77bef7d5a31b443b7dfb5d5b7db7db6b5b37]
def ordinary10 : List Nat := [0xf01ff7fd5dadbebad7fffdffff55b6ed1d6d1b7b7bd777bef7d5a37db6b5b28,
0x1e0ff5dd5febbabfadb63f6df51bb7bfa8eebbbebd76ffadff5b7afed5ef6beddb776d7ebbb5ddf56badb5deddf401f7d5dac63fafad7fda8df5f57683ada3adedef5ddefbdf568fafaf76c6fb6d6beaed2c,
0x3b5c01f7d7751f7d5dad803d63abaeb5d5b7afabeaeaeed075b4768df013ba04f7b77f6adfed7fd5d5dbb758ff7d5befebfb77bb7bdf568ed7db6b5b2c,
0x3ed6c0075d1da06fda3adebdaffabbd41efbed77aa3affab6f7f7fbfdbea00fbfea00edefa8fbeaeb6800f41e8deaf5ff6add7fd5f5affffaf56eaf5ed00001bd7dbabb5b5b1debeef683ed76b7d75d63b6eadd75ddaebd6faf5ef55f7d41feffaebaed751babaf76ffb5ed75ddbdebdeedff6fb1daf5d7af5ebd6ebd7beef7d5d476b1e8fb5ff6dd5f56ed31,
0x1dae0e803d53a35d6fbedefabb5b76b1baeb5ff7ab6df6d1d6d1bfebd5ddbefb7aeef77bdf568ed7db6b5b2e,
0x1b803add07daeb75faeaebaffabb68003d758f6f5ef55f5776d741d6e8dd5ddbdebbbddef7d5a37db6b5b28,
0xdc01d01fffeffffabbdf5756869ebaffffffffbfffffffeab6ffabb4001db7d1f5c063adb7fd7fdff6bdeabb476b68dd5ddbdebbbddef7d5a37db6b5b2d,
0xfb5b01f7d5dadd75dbadbabfed5d75baf6803add1b75eedff6bb7bdebdeedff6eebdf77bead1f6bfedbab5b2d,
0xed707407df576daeb637d636eb5d5b6fb68ebad1bfebd5ddbefb7aeef77bdf568ed7db6b5b2d,
0x7dad803ed76d75b1dafd756dbaf680ebad1b75eedff6bb7bdebdeedff6eebdf77bead1f6bfedbab5b29,
0xed7006eb7df7d5dafab7f5f5affbfeffb56dbb5d6f68eb68dd53d3dfb5ff56bb76efb5befebfb77bb7bdf568ed7db6b5b28,
0xf001defa8fb5d6d0074746f57aeadd6ed1ff6ebaed751b7b7bd777bef7d5a37db6b5b2c,
0xf001fba83eaf57f7fb680efbaeb6fd7d5b6ed1d6d1b7b7bd777bef7d5d4757b7d5d1bedb5f56ed27,
0xf007af7d75f77d5dadbafb5adb6edd5f7fdd5b6ed1d6d1b7b7bd777bef7d5a37db6b5b2f,
0x3c07db5befabaeb18debedd5b6ed1d6d1b7b7bd777bef7d5a37db6b5b28,
0x3b5c001db8eb47f57df5771dddaed7df7db5bd7f5fd6bfa3afafab7e3faebd7bfebfed5b60e0c006d8df7f7f7f5fdead7db5bda3feebfdffbfedfdd7d5a37d535d3dfb5ff56bb76efb5befebfb77bb7bdf568ed7db6b5b2e,
0x1dae0000866eb0eb7d5f6b6fbeb419bafb5b76bd5fdfeda0fb4001f7d776fa8fbeaeb68003fd07fa3feafd7fdab7d5d7fd5eedf5ddf5a0ffbfebaebb5afa37effefffaeeaeeddeef6f5ddeef7beaffb51d7466d6e8ed7db6bef56ed2a,
0xf001f6badd1faeaebd7fd5da03add4dbdbdebbbddef7d5a37db6b5b27,
0xfb5b00076ba3a3ada3b7d5b5f7d41d77beba831baed7efb7debedf6d75d5ebeddba8098ed1ddef7fd77fbfebfed5d75baf6803fedebefab68dbaf76ffb5db7bdebdeedff6eebdf77bead1f6bfedbab5b2f,
0x76b8fa03ed75b768dd5ebab6df6beaeed1d6d18eeb9ee7a7bf6bfffead76edf58f7ed6fbfafeddeedef7d5a3b1dafb6d6beaed2a,
0x3c76d04936375b7bdef7ed47addef589b77bf6aedb7f7b40001dae8e83b5d1d7df51d68f5f6baed751d01d1d75d76bd7fdff5d5badda00fa9e8ff7fd7fdbaebded68dbdbdebbbdf7beaea3ab1bedb5f56ed31,
0x3700741ff7fd5defab68675d7fffdffff55b7fd5da00fd5aefab7fabfeffb7af7aae8eb68dd5ddbdebbbddef7d5a37db6b5b29,
0x3debd7d63e800eb7df575d180ffabeaebbd180dd75afb751bebeaefbaed768ffad075b475bd7bef475ddaf6f5ef5debdf7bfeddb5bbfbeffb7fdead1d8fabd75efbb756beaed2e,
0xf001bd6dfbbf7d5d7eefd7f50076b803b68dfab76ef57d41d6dbaebb68faebed1bb5daebb5800eae83ae8fabf5ff7fd756ebd7d5da0ef5b476babdbdebbbddef7d5a37db6b5b33,
0xf01f6badd7ebabaeb7683add1b7b7bd777bef7d5a37db6b5b27,
0x13b5c07bed75ed7560000e80ed75dded6d7476ddaeb8e3feaddaffbff7fef5bfef5b7af5bed007575f51d6fbeaed75803a3a307dd3deac7575d6bedd5bebeaed075b476babdbdebbbc1b7ac776ebd7b77bbdefab460dff6d6d7db7db6b5b2d,
0xf007df57df575b5da3adbac6375faeadd6ed1d6d1b7b7bd777bef7d5a37db6b5b33,
0x3c07df576b6e36eb5d5b6ed1d6d1b7b7bd777bef7d5a37db6b5b2f,
0x1e00eb7da375b757df575d6ba3b46375c6db5f6eadd6ed1d6d1b7b7bd777bef7d5a37db6b5b2a,
0x1edebeb0001e80e8ed75b5ff7fd4746dbbabdefabfeffbfeffad6869ba00035a00c75a306273fc75bdfadfeffffaffffb56eb01ed1e8e3da38eebfffedaeadda368ffffbfffeffffb7dd7d5a36f5efbd75d75ef5ef5debdf7bfec75efadb5ff6d6b77f7ddff7ab46f47df506ef477407b5d1f5ba86ebaed7adc1bafab83d75eb775dad6f7ddbab5b3a,
0x1b8fa0000020498ffffa8f7d7fdbb5f7d5f7d5daeb1301bebeb5f6f7d7fdab6fb5db475b46ed5ddbdebbbddef7d5a3b63afb6d6beaed2b,
0x1eb7bbbebbaebea00ebad1e8fa375f51fd477d68faea306bdbf7bf7bf7bf553bdbfbdeaed7ab7fd56dd07efad075b44dfbfea3febda837efad7b6003407576b7aed1d1d6bed1bb7575dac7ebadfeffaeadd5bfeaed077afab4004efabed46dec01e37d47d7ffabd01bae8ebeaebd75ebd63ed75b5f5d76bbaf5bd5fdfedbbdf7aeef7edf7bdefbfd5a3d1badfb6fab5b39,
0x7803efabb58c7abebeb5ff6a37d7d5da0eb68eb7b7bd777bef7d5a37db6b5b29,
0x3eaebfbbfaeadb7d47abd1dbea37a9d7efdfbf547bf7df6fdf7bd5daf56faadba003adbdadbdeb7bf6a37beeb7f68375d6c63f6af5eb7f7b41f7ed6809ebaeaedd7eb6b5eabae3bfbf7bd5ed58fabefdad7b603b5fadd1dbadafbeaed7db5df5adf576fab6eaeff7fd7fdabb5dad768003bd68fad1d8fad1d8e0036fabbb5f7beafbd7756d6dd6d1f56f63ebf5ddadf57f7fb6ef7debbbdfb7def7beff57fda803efbed7aeb5f7feaeb7db5baeed6fa8edb756c1d68ddfb6fabef56ed34,
0xed70001fff7ffd5f51bb76edbfabb5d418eb5b5b7fffffdffffff547d4001d13dff7fdff51baf5ddbbaf6fabbaddd7d5dfd68c1faffffbfffeffffb576bbdf56ebfeafaf7d68000024fa27d1ed7d5d7daeb41ba3741e8e3bb1ddbbfd58fabffebd5ddbefb7aeef77bdf568ed7db6b5b2d,
0x3c077fbfeaef7d5ad0eb1ed7ad7fffdffff55b6ed1d6d1b7b7bd777bef7d5a37db6b5b2a,
0x1e3bef5beadbea3dbaf5eb7f7b40075df7bfea3efabada0ea000003fd0757d575b474435b1d1e8eb6b58dbad756eb7683aebfd7fbfffebfffed75dad1b7b7bd777bef7d5d41eda3f57689b5b1bedb5f56ed34,
0x3c07daeb6ef5d5b6ed1d6d1b7b7bd777bef7d5a37db6b5b2a,
0x1e03efabadfd5faeafeaeb7680278f7abaeb7f51b7b7bd777bef7d5a37db6b5b2d,
0x7f7b5b01f5a098f7d5f513d7fdff577beaffb6b1d75d68000ed7475d68ffff7fffd7fffdffff55b6f6ed01d6d1b10eadafab7776dff6b6dd5bd63dd6ef7bd7f7f77f6dff6ef77ddefab41bdaedfedbab5b2f]
def ordinary11 : List Nat := [0x1da3fb6b80f1effaf57449d6b40007f5ebb6f5ed7ad7f5ddf576b07adbaef41d76bfeb1dd6fbfbd6ef538e383eadafbbfd40007fdaba003af5ba3a3a3eaeb6f5adededefd75bdef57ed6ebbfabb776febfadfff7b407daeb6f56daeadb7d75d75beaeed1d6d18e0f5dd6b503ed6f5bd0eadfbf7ed7fffd5aeedf58f7ed6fbfafedde3d01ac7689d126d7fffd5b7603adf5777a0edbfffeafafeddeedef7d5a3b41eaf1edeae8df56f6beff5b1dd7a9eff4f7ec7bf7eff7faffffbfffeaeb6bedbbdb6b5b33,
0x3c07d1d7d5afbea3abb5d76b71b6d7fdff5d5b6ed1debead1b7b7bd777bef7d5a37db6b5b2d,
0x4ed71ff5dbb77bd6bdada03ba3add7aeffaa9ed75ddebd6fb401d1da9ed1ff5b5f7d4746fafb5daed6febeb5d7fbfebfed5b6ed1deb5a36f6f7aeef1c4eed6d18e3adbd7a9f475baeb75baeb5ed6d7769b6f5ddefbdf568c06b1b75b5f6f76f7d7a8f7ad6ed5ed7db7db6b5b2e,
0x76b80eebbaebd6fa3feaeb01f6bb5d6c6dd7af5d5b6fb68ebad1bfebd5ddbefb7aeef77bdf568ed7db6b5b2c,
0xf1daed809f57a3d7adf57eff6fba03efabb5baebadafafad7fdabaeb7683add1b7b7bd777bef7d5d40744dde37b6b71b5b1bedb5f56ed31,
0xf0006fadbebed77bbea3eb7dfabb5b401dbae00eee8d1f47d7d6d71bebeb5ffbab75bb475fedd75dad1b7b7bd777bef7d5a37db6b5b2f,
0x3dbd7d600fbeaed6fabd5f5f5affb57d5d6ebb47400634debfefaffafeffb7feebefabadf51b7af7de89dda36ed75ef5ef5debdf7bfedf5775ebbfbeeffbd5a3eb6f7ddbab5b2f,
0x3bf7f5dd77ac01f6badbf5d5b6ebadf577680000eb6ed076b06eddf6fead01dddb5fd6b06dbfaac60f68ebd7b7edfbdfeae8eb68c7c0741f6ad021f569fe877efdfb5ffff56b803aebb410debbddbfab47faac6fbf7eaebdf7bd7ae8ffb5600febeb5f5707f5f5afab1f47adb77deaef7f5f58fd5efbed6fbfafedfd7bffef7bfedf5dbb7efbfedff7ab47baeedf6db7ddbab5b2f,
0x3ed6c0077dfdff51ff7fd5d6d0740758f58ec18ec76ebf5ffff6add63f7eddbeaebbadd5ed1dda3fedd75d68db7bb7fda0fadaf7bd7bddbfeddbdf77bead1f6bfedbab5b2d,
0x1e03feffabefab76ba0eb53aebfffeffffaaed75aed0075beb5efd6faff5b75b47d5bdbdebbbddef7d5a37db6b5b31,
0x26e3ac6fa8036eb6deb6f40747463af5fad7bd7adf6803d6ff7d5afad7f7f576bac7475f5b5f5f5afb7ffdab6dda3ada36f6f7aeef1db77fabbb7bd777bef7d5a31d63eaed75ed7db7db6b5b32,
0xe00e8ebdf706fbbb7d5f7fd401daeb5b5c7747debfeb4007006ed78f747d400075f1ee3dff507bebaf5d75aebee83dff51dddebeadbbfb501d47683d1eb707dffc603ea271d471dd1f7ff7f7ff57df6fdefdefdefd7f7f50001d4187475dddbb58ef7fbfbfffea3add6efea3feb5dbeb7bdf77b7f7bd7f7abed775efdefd57bef576bdeafb47fdabd6fb41fbfb6d43bfbfbfb5a3e03a0ffff7fffd5dfffeffffad76edbefbfeffabd76edfb7fefafed41f77b5f7daf54001f5bad7abd4773fd6d6dfeffa8ed80273fd1db75b1ff468ebfd7feb5b477fbfeffb560ff5b77fadd5f7780fa368f6d3bebb7d6ba3aedf6fb6baed5db76dbef80e8dbfdff57dbfdff5aeddb7df7daf5dbb7edffbffbffbebf7ff6a840dfffd1ead8ffff7fffd7fffdaed76ba8eff7fd4007ad7471ebac06d836db60fa0f77c7bbeefb7fd7fdabea3537dafdfdb6bdb1bdeffbfed5efdf01fb5fd5edf4007fdff57df56c433aebfffeffffaaddff57effaef7fd7575f57b41f7daf541d6d013c7af5f5effaffb5636deedff68003febebfedff5eafaeebfabeed1d6eb5badf4075bad6e37df77d75ebb76f6f7d6dd7a80fabbc7be3e8ebadf5ebdf7daffa8027bed776fabeae8df5badba3beb7fd6fbd6debfffea3b6eda0f7d5f5ddf5f7df6fae802624c7fbeaeddbdbdf5b75eeefbdfdfedfdfedf5d8ffa00f407adad9b76881377fd58f6ff7fd756dd5d7bdebdef7beef7fdeffffa8faeb5ddef5ef76ffb77013ff56df6b7fbedaf7df7efbeaf7ddef7befbf7dfd5a26da3ed07d7fffd75d7075d6bfeffbbfedbfef7ab5b31,
0x78003eac18dfefffafffb568dd6eb1f6bad8ffa8c6f5d5bebeaed075d6d1d6bdbdebbbddef7d5a37db6b5b2f,
0x780f5d7daf41d1dae8c7f5d7fdff501bd7d75defabfedadf501b7b563d6d1fd7fff7fffd7fffdffff55bafb5db47fffdbbaffffb776bead1babdbdebbbddef7d5a37db6b5b2e,
0x3ed6c07daeb6fd756dbadb7b476bd68eb68dbeedff6a76bdef5ef76ffb77df77bead1f6bfedbab5b27,
0x3ed6c007daeb76d1faeaed7affa8ed7d5ed04dd5d01d6eada093d7dff5d58dbeedff68ebad8ed7bdebdeedff6efabdf77bead1f6bfedbab5b2a,
0x3c7d001deadf7df5ff7bbf7beefbfd47f5ff7fdddfbeefbbeff57fdff7fdbf6fbd5d4683b627a00027a0ed13d1ff4013d63aff7fd1ff5f5a9f5ffa009eebfd7fd6affffbfffea8df5f57683b5b475bdbdebbbdf7bead1c6fb6d6beaed2f,
0xf01f6baddae36daeaed75aed063febbada35bdbdebbbddef7d5a37db6b5b2b,
0x1dae000dd1d77d5df50075a3b46eb76d0077dd75b1fafab77fd5f5efad075b47d7dbab1bffebd5ddbefb7aeef77bdf568ed7db6b5b2a,
0x7dad803bbedefa36f7d75f77beafb6b6ceefa3bbebabfeffbfed5b6ebb5ed1f6ed01efaeb7ddf5f56efbad6df41f501f47d75b5b6bb7beffab6f7d756dbeefab7ad75b475b46dd7bb75c1efabbb7bd7bddbfedddaf7ddefab46f6bfedbab5b31,
0x3c07df576b75f5d6babaeb7683add1b7b7bd777bef7d5a37db6b5b27,
0x7bd7aef5803efabb5b1301bebeb5ff6adb6ed1f7faf475d6d1b7ebd7bef46ebbaebefb7af7aef5efbdff6faefefbbfef568ef5af41d75d7eb7ddbab5b29,
0xf0075d6b8f5df7eaf6bb5dafb5b8dd75add75d6ffbeffaffdd5b6ed1debead1b7b7bd777bef7d5a37db6b5b2f,
0x780ffbfeafbeadf543375ffff6afabadda003ac76eb686eb7b7af7abadf51b7b7bd777bef7d5a37db6b5b2c,
0x3b47683b6d07af5e3aeb7fd477d7a83aef7ea003aa60cdfd6dd75bf5ff7ff7ff7ff57df57ff7ff7ff7ff57d4004e83e8f5a3efffbfbfabeaeafeac7a0dfbf7efdfbf7eadb60efa8e8fab7eb5b6deded5d1d6ef577d40001ff56d75b7ae03ac01daef5da3fead03eadbea0edf57d5f575b7b7b575dffff5bdb007fdff57df5ddbeaed6c01f5b04c4df57f5f5affffbfffeab6dda3aeb46dec75ebaed75d7f5777ff7f7ffdb77bef5dde3df7b7dfbdf7fab44dd76db5fb6fab5b30,
0x9b83edadebdedaebdfb5ff5476bbd68edbeb1efbadbd41db1dbabad75689d6bd7adbda7d6d7b7b6f6aeb6ddadb7ebd7feb5ef5eb7da03ed75b18d7aeadb768eb68dbdbdebbbc6b6ffffaaeedef5ddefbdf568c07db5bbdbef5d5ed7db7db6b5b2f,
0x780fed75b7fd58dd75afffb56df6bb68ebada36bdbdebbbddef7d5a37db6b5b2d,
0x3ed6c1d775d60875c6f5ef57b5ef7af7aebfbfda80fb5d6dfaeadb6ebd1f7df6edf5f47bebaebed5b7b4776edbbd7f7f5751d6d1b7ddbaebebeb5fd58ed7bdebdeedff6efbeef7d5d401d74defa8fb5ff6dd5f56ed2c,
0x1e0eba000e0e0fab6beffafffd575ef5d18080018fa0f7eaeb1bd7eaf7adbed4001836bdd1f6ed7df51f56dd75f747afbeaed76ba8eed7af74075ebdd13d7f5f5affbfebfed5badda3feffffaebaeb46dedef5ddefbdf5750007b07b1db5d5d75ed1bedb5f56ed30,
0x4ebe8db7d6b6dfbeb6fddfa03ebab07befb5ebfab8ebeb77effba80000e8f5fdfd4747add077ea3a3d7a0fba03a3a3001efab757bb5dd7bafdfc77f7dff5ffbaefefbfebf5fbf7efd40007ed5df57a00df53ee8f8eeef7ee3ef5d7777bf77ff5ffdffdffdffd5fbdf50001f6babd7fd1bbef5dd7d60276d7f8ef5effa8ebf5d58fbe36eadedfbef7a8000000efaebaebf575fa8e8337af8f7df7dafa8eefbb5befffbfbfabfbfbbeafedffdbbefb57abb5fbdf5d5b7407fd47dae800ebb5ded75bebeab8c0631ffab6ef5d1d6dba00f4741eaf5d1afeb6eebb6dbdebe8fa3d7b77bdebfed075f5bbd75d7afed013dbdaf41ef77d4768ebd746bf5776f5eb7da83c76edbefdafb7db400007fd7fd507b41dddddd7dbfefffbfed5bdbfa8ffaffaafa80ffabebaf5e8e8ffa80003eac00777bdff7fdafabed6b1bea037d7f46dd1f68df568636f6ddeaf075b75b75bb6fbf6bedf6d7bdf5b0001fff57580e89ebfeaeebab746e803fffffea83aeb7fffd7fffd575d7ff5d7fd41ff7fd5d6d775faffffb51debd775f6beafb6800dffd471d6e8ffabfebd5dd800eb1bd6effabadf5f6bbba3feafb5bd7abefbef7f6ddefdf6f5dde0376bba3bac775b7dbef7bdf7faba8003af5b8eb5eb683d5ac75ae8ed1ebfeaebef5afdb7d5f56ed34,
0x1e0eb0076ed6d7b75dbfabaf5d1e803aef46de8eef75ddeaf7aebd7adfdfedf7501f7d5d6dfaffb56dbb475b46dedef5ddefbdf57501d831bb5eed1bedb5f56ed2a,
0x1b80035d1d7b5de8dddbf6fbfdf7fd5f501d1b6b7aebaf6eff7dff575f6b7af5d7bfefbfebfeffffbab6ffabb4007dbc7bebefafdfabf5d75dafa8eb68dd5ddbdebbbddef7d5a37db6b5b2e,
0xed70075d7effbfeffabefabead0eba3aeb5ffff7fffdffff7fffd56d8dd6f68eb68c7bf7efdadaeeddb7dfd7f6ef77bdf568ed7db6b5b31,
0x1e3e803feffa80ddaf47e8fb1f6ed77fbfeafb5b5f407d1f44ebd13d4ebed7affffb56eb768eb68dbdbdebbbdf7bead1c6fb6d6beaed2c,
0x1f6fa83ed07ad83d6de8dd076809b0136eeef56f7fefffab68ed77df757f7ff7f7ff7f7ff7ffabfeafffbffefed6d6ddb0741dbbab5fd5d7b6000ebd7bdff7fdff576ebaeed7d5d01f5d6bfffeffffbfffed5d7affabb407dadd0074746e3fd7d5b7bfefbfeafbeac6dec75eed75d76b7abfbfdb7df7aeef06dd7b5d7af5c75ebd6fb7def7dfead137d75fb6fab5b2e,
0x780000da38f4049ed7df7fd40007580ec7adbbefffff7fdfff5d7daff6ea3f6b5dea03af7a3ff7bb75f6ba8dd7b7dfdef500018dd6eb476eb6befa83ad747afb46ebaebfeffbb5d474744f5fa03a3a26d13c7fffbfeffaeadd6ed04ffa000204f7fffdff6ffb75ffff7beebfbdaea36f6f7aeef7defaba83bd5db5eed1bedb5f56ed2e,
0x1e0003e8eef7aed603efabbfdff575b5bd63dbb75deac007fd51d01d1d13a27aef5d463afebeaed001da3b5ebd5f76df57fa3ada3b5bd6bdbdebbbddef7d5a37db6b5b31,
0x780eff7fd5f7b5b433d6ebfffed5b6ed1d6d1b7b7bd777bef7d5a37db6b5b31,
0x1e003aeb7d5aed75a3ed75b07fdff55faeadf5f576800360f5b6c1d6ff5d6d1d6bdbdebbbddef7d5a37db6b5b2b,
0x9b8ffae8eb6ddb5dedea383b76edafbeafbb6b43b6dddafb5dbb6f56fdaffab476dd776edfea3ff5d1ffae8f475d77afb5d77abddadd7b76003f5faf47fea37ebf5ea0f6ffafad7df506e893d6ef7bd7fdff55dafbeed6e3add7faeff5ff547fd075d6ffaffd7d6faff7d7fbfebfed5b6ed1ff7beebead1b7b7bd7778edf6f7aeef7defab47d8c76bdafb6fb6d6beaed31]
def ordinary12 : List Nat := [0xfa83ea3a3bf8efeffaeb76eed7fd8318dddaffbfeffb7db5bf57ff7ff7ff6b7ffdfff7f6b6b6ed8310fb6b7db5b6f5f6bb5aebdb007471d47bd1d75b7a9d75baf7fdff7fd5db775f7beac78db68e8da6f7fdff7fd7fffdffff7fffdab6dda3ed6d1b7b1dd75db7abfbfdb7df7aeef1f5df6fef7dfead131b463a37df7d5b75fb6fab5b32,
0xf001ba3abbd7df575dadfaffbfebfed5b6ed1d6d1b7b7bd777bef7d5a37db6b5b2a,
0xf01ff7fd5f6b69f566ebfffed5b6ed1d6d1b7b7bd777bef7d5a37db6b5b29,
0x7803ed76bad8ebadfaeadb768ebad1b7b7bd777bef7d5a37db6b5b27,
0xf007d6f47afb5dd6ebd75f7b5bf47d13dff7fdff5d5b7daeda3fef7dd7fdefbada36bdbdebbbddef7d5a37db6b5b2d,
0x3c07daeb6fd756dbb475d6d1b7b7bd777bef7d5a37db6b5b28,
0x3c07df575b7ebfed5b6ed1d6d1b7b7bd777bef7d5a37db6b5b2a,
0x3b5c01dafb68f475f5faf7dff68ffab747b6ebabaffbff6fabeadbbdf56db40768ed7fd53b44f7fc7fffbfebfffeffffdabeaebed7d6bd75daeeda3d7faf7bdaef5bea375bc75dfbf7ed75d5ddbb6dbefebfb77bb7bdf568ed7db6b5b32,
0x3b5c01f6badd63adaf5d46faffffabfdf575f5f6bbb683ada3a3bbde3dfbf7affb5aeeddedbbefebfb77bb7bdf568ed7db6b5b2e,
0x1b8fa00eedafbea3aeeed7fdff575d60003b80e38ea03a3acebfaf5ebedff6add7daeda3ada375776f7aeef77bdf568e3afb6d6beaed2b,
0x1e003ed75b1faeadd6ffabb41d6d1daebafb6eae8dbdbdebbbddef7d5a37db6b5b2a,
0x1e03ed75b7af5d5b6ed1d6d1b7b7bd777bef7d5a37db6b5b29,
0x1e0003b7476ea3aed7776bb7dfa80e3abb6bbd77dd01b75dbaeaebed7500131ba37f5faebdff7dff5f56eb768e3ada273fd7fdffff5ff7fffd75debed751b7b7bd777bef7d5a37db6b5b32,
0x3b5c075d777d7debabedebad6003a0e3abaef5df747aedaebf7f6b7eba3afeebdff75effbeffafab6ddbdb47fdefbada37fdbd5ddbefb7aeef77bdf568ed7db6b5b2e,
0x3c01b77bea3b51f57d5bd7da375eb77aeaebb5b6eb7bebab6daffbfebab6dda3bd6d1b7b7bd777bef7d5a37db6b5b36,
0x4fad7ff57adba1ff7adda383abad7ed76ffbd6edefed8edbadf6b7deaf6bfeb76bdbb007fbeffb5d7d5bf5ffff7fffed5b6ed1d6d1b7b7bd77783f56f63ebafb1d77f7fb6fbedef7defab460c75ed7db77b6b5b2a,
0x1ffdb6fffb6dbdedebef58fa00fb5d6fabf5d5f5758eb5df5adda00027809effa8fb5d5feb47501c07dab47febdaeb7d46d03ed5bddfef440dd476d7475bdf57bbb7af7aef7aeefeff7bfedbaf7defbbead1c7d1ff6afab6376d3ea3ad1beb6badebdf7db756beaed2b,
0x3c07df7df57df5d776beac7fafad7fdff7fdab6dda3ed6d1b7b7bd777bef7d5a37db6b5b28,
0xf01f6badbf5d5b6ed1d6d1b7b7bd777bef7d5a37db6b5b27,
0x1bd06dbfdd7bfe83eb7d7dff75ed7d477df77dff50007fead60f7dff746eba8f7f7fd407aefaea3dea0fd400077aeaef418ebbbbea3dea0eebedff6fb75fa83badd7d475dafa3bebaeadd7edddbf41f51d76eafa3bebaeac75d777db7e80c746eeb7d76bafdbafdbbb77febebac7dbfaffeffea8003df5d75f7bebbbe831b75bdf576bfed41dc6daeb41fabefab7ebd7eabffbffbffb7d75fff7ffdfdbebaeaf6bed00013f5f7d7d477d41ea3bdfd47fd5e83d5b6e800376bb5ddaf6b6ed001d5d68e0c7ada3ad1b526d7a80060eb5d63b5daf40183ad758fadaed7d7d63d6eac76b75890db47aebaffaffbff6beb7a7b46dddefedfde8df5efed01d46eba00db6ed7aded7b5ed7af7bdbdb7fda836dbb6ba37af7af7aeafb5daea0dbbb5dbdaf7d77d7df6bdebdebabed76bed7df563b5893aec1daeb1f1f01d1ec01f5c7bdaff7feffda37bdeffbeff7fd5ff7b5ffaffad4faf5dbefdaebaf6fa003efa8fbeaeb600e8e8fa8faefd776db6d7fdab75baebd75ed00775ddbd7bd7b757da3afaf7af6ae8ed1ff6ebaeb46dd7bb1d1dddbeac77beaefb6f576b77db7d1ebdebfed7d7fdbbedbdfdfeff6faf7bdef5ff57fd6baed75d7beaf6f7af7bb7fdb8fb5d75dfedf7af7bdf7bfd5ff6a03aeed63aff689f68d75add740007d47ebd7aeffb6fabef56ed38,
0x9e3ed76d75bab6db76afad76b01f5baed1f6dadbfed6fbd475d6fdabfeb76bdbb0076eb75d5fd5c1ddbad75fdfd5d7583d7aebeb5fafb756fafabb4013e80e3e3ef80e3bb7fffd5d6d1d6bdbdebbbc7d5d7fded7d6b6f6f6f7bbdefab463af6bedbb6b5b30,
0xf1d751ff56b7b57db76d7fdadd58e3eafef57fdaeebaebdbb407fdff577beadbebd07fa3f5afa027bebeb5ffff7fffd56dbb475b46dedef5ddefbdf5683ed1bedb5f56ed2e,
0x1dae00daebed75d71fafb75075d6db68dadbebea0f7d7fdff51beb7b41d75b475f7efdeb6bbb777dfd7f6ef77bdf568ed7db6b5b35,
0x76b800fb7d68ed7dad800ed1bebed6edaebb58375d6d7affbfebab77fd5f5eda0ef5b5f6eedf5637d5ddbefb7aeef77bdf568ed7db6b5b2e,
0x1b75ddaed7d476eed7db5f576ebab7d007ed1db7576eed1375dafbea00ebbeaedda3bdf51daeed0637d7db5f7d4775775aebb775d41f5def5f5f6d6d75aed76edaffae802751d1f51f5def4637a375daf6bb5ddb5dfeffafb7fdab75ebeaed001d6ebb75bb7680e3bb1dbbde3fdff577ad68ed6bdbdebbbddef7d5a37db6b5b2f,
0x37000076b5d7df575d6eb5fdb5adb5f6eadbfeaeda003ada375776f7aeef77bdf57501d7db6beaeaed32,
0x3c01f7d475eaf8eafaeb7d5dafab75aeb5ebabd6bfeffbfed5b6ed1d6d1b7b7bd777bef7d5a37db6b5b2d,
0x438ea0035d1dd76b6b77401f7d475f7d6b7e8000ee80f5a3ed47daeb5eb5ebfed5badda3feddd7d5a36f6f7aeef1dac75d5e80f5adbfb5f5ddbef7d5a31f6c7dad756ed2d,
0x780fb5d6deaf5d5b6ed1d6d1b7b7bd777bef7d5a37db6b5b29,
0x1e03efabadbed68d5adb5d5b6ed1d6d1b7b7bd777bef7d5a37db6b5b31,
0x7803bee8ebbefd6bafd00183183747fafabaeb768027bfeddd7d5d1b7b7bd777bef7d5a37db6b5b2a,
0x3c0137df6bafabeafd7fdffb57d5d6ed001d7f5ff1feffabadf51b7b7bd777bef7d5a37db6b5b29,
0x1e00fbeaebefad6fd001b680fabad1f51f5d7af5d5b6ed1d6d1b7b7bd777bef7d5a37db6b5b2b,
0xf00018df7da0dedbafabb6b01faffbfeea3d7adf5f57683efab68eb7b7bd777bef7d5a37db6b5b28,
0x7803ed75b8fd7575eb7d7d5da0eb68eb7b7bd777bef7d5a37db6b5b28,
0x1dae000fb5daeb7d47f5f5ae8daf5d5f575d0006bfaf5d1baeb475da3aed76eddbaefa8000e7affabadf5addbaf475d6faf6ebaf6ebb5df5063aed6eafbd5ff57db6d00001bfa03fdff1feffabaebeaeea3b5f5b46fffb6aeeddbb7aeef77bdf568ed7db6b5b30,
0x370001defabedadbfead006e80daeb7fd5add5ff6ad83a8d6badd6d60c636beaeb7effabb6d001d6d1bb5776eef5ddeef7bead1d7db6b5b31,
0x438003add68efaeb5dba31d75aed7a03ed75bae8daf5d5d75bb4004924f5d6e8dbdbdebbbdf563f56fed1d1bad6f5ddbef7d5a31f6c7dad756ed2c,
0x31bb6803eb7b41ddfabeafafbfaea271da3b5ddb6b4d68dadbab6f6ad001f5ae83bbebd4757d5efbea376dd7df560eafb6af5d75efb7fdff756dbb47df56d1b7b007d7d5bbaed075dd5e9ead6d6fa8efad76f7f5001fb5a37dfd5077abb1c1dbf7ed7dff5775ddf7f5fd6fffbdbdebbbc7add5ed013dbda3ead13afdef56bb77ef7d47afbfafeddfead01803a27b756db6deadddb6fb6fb7ab5b2d,
0x6e0003abededdddfeaeba83feaeb5d6beb6b6d7fffdffff55f5ffff55aed7d7fabb68003feffb5d6d1f57fffd6aeedef5ddeef7bead1d7db6b5b36]
def ordinary13 : List Nat := [0x78003ed75d6c18debf5d58f46dbfeaed075d6bb58dbdbdebbbddef7d5a37db6b5b28,
0x637fd5d7ff575ddaf5fbf56f5800dfeffabbdf577d7beaeac6034fab75d0076d4dd7fffdffff55b63b4076bad1b4f76f7a3e8f6bd6bb6d76bdebbdb5d7aefeff6f7fd8ff7dff6ffbd5a0f5d7ddbebab5b32,
0x7800031f57c6f7d4768031fd5d1f7d5f1baeedf5f57575d7d6f5a000003bd406eba3bd41debad7ad76bfeffbfed5badda3feffffaeebead1b7b7bd777bef7d5a37db6b5b2d,
0xf00006037c1b3df51d0075aed01daf83aed75a76efaffbff6afbdbafbabf401f7a8df51d41d7d5fabd1fffeffbfffed5f6bbabeb5aed00001ff5d1ff7fdff6bfeddd7d5ff7b5d751d5bdbdebbbddef7d5a37db6b5b2a,
0x780000d80fa80ed81aeb7d77edf777fd46edbaffbfeeac1d5e83ad77d66fb66fb7deeefffeffffbfffeab6dda3efab68dbdbdebbbdf7beaea037db6beaeaed38,
0x7803aebed75d1dad8eafb6af5f6eafab7d7df576d075b475bdbdebbbddef7d5a37db6b5b2a,
0x3c07df575baebad7affb575d6ed01febadd1b7b7bd777bef7d5a37db6b5b2c,
0x1e00dddf7befafbd5f7bebababaff5fafb57fdff55d75bb401f46ed7aeaf63ebb5edd5edd5dadd1b7b7bd777bef7d5a37db6b5b2d,
0x7803efabadd1eb5b1faeafab77afabb41d6d1f6b7b7bd777bef7d5a37db6b5b2b,
0x7803efabac76b63f5ff6afab7d7d5da0eb68eb7b7bd777bef7d5a37db6b5b2a,
0xfeda0e003bd1c75d5a0edd4ebaba836bd63af7d41d1b58ebaf475db5befb1b5bb7b7eefb8ed1beed7b7fd1d5ddbfebbdf7df7fdf7fd7defbfefbfebedfeae830006bf51fb58f7ed6fb5b001d6b68ddd5f5d41b46eafabdeefdfdfff7bfbffea8df7ed60fb5bbdea03ab76dddaebab6bb77b5bbbb7b77fabb75edf57feead0f41bad77fbfffeffbfffeab6c076b77da8ed6d18ffbfeab1275ed1f5756b5f5edbb75f46dbbdf7d7bef5fdfd7f5bedc01deadf5b401d07680ebd60378deddddfdfd401bc4c01eaddefbefaa3efa8d8dde80ebdfc744f580fa3b6d6bb77bfa3d60ef46d6ddefebfb5fff7fffbdf51b6f7bead1dadb68fb7b60376da6eddf575756ed2f,
0x1fdb5c07daeb6eadabd756d8edd756eea3ada31d58ef47d071ed6b6b5dbb7d68ff5dbdfd7f7f5fd6fb776f7bead1db5dedbab5b2e,
0x7800fbeaed7df5ac7d6d07af7d5aeaebad0075f6a0efabed468eb77affb56dbb475f6b68dbdbdebbbdf7beaea037db6beaeaed34,
0xf01dbeefabedadbeeeaffdd5b6ed1d6d1b7b7bd777bef7d5a37db6b5b2b,
0x1b8000fefeafb6b6fbbabffed5b7fd5db40075b46eaeedef5ddeef7bead1d7db6b5b28,
0x7803ed75b18eaebad756dbb475d6d1b7b7bd777bef7d5d406fb6d7d5aed29,
0x6e0003ed75b7ebab63aeb7575f56eafdff576da003ada375776eef5ddeef7bead1d7db6b5b28,
0x3fb6b8003f5d680c759efb5dad7db5a3b1badd7fdeac1aed5e8ffff7fffdd5b63b5bba8ffffbdf56d1803ebfef7f7dfd57449f7d5ad6bb76e8fabbdfd7f7f5fd6fb776f7bead1db5dedbab5b30,
0x7803ed1d7df5aebf40768ed18ff5d5d75bb47febfeddd7d5d1b7b7bd777bef7d5a37db6b5b28,
0xed1ba03b683efb51befdad7d4007fdff575d5bf5ffff7fffd56dbb5efad1d6d1befdfbd7abbb075d00744dc7ed6fac1af7dd6edeafb7befbedea0dfbefb5bbd58ebbaffaf7df57bd6ddf7df5ebdbbc75da3feffbfea36b7bdef7bd777fab40768faf6fb6fb7ab5b28,
0xf00063ed75ba83a3adaedad6daead75bb4409effabaf6d751b7b7bd777bef7d5a37db6b5b34,
0xed70007daebefad6eb475adb40747463fd756dbb5efad1d6d1befdfbd7abbb7df7d7af6ef77bdf568ed7db6b5b2e,
0xed7001f7d5dad8e8eb5d75affb56dbb5efad1d6d1befdfbd7abbb7df7d7af6ef77bdf568ed7db6b5b2b,
0xfb75747fd7abd1d76bd7bb75fefbd7fbfeea3da3fafff56bbaf5fdd5bd6000ef576feaddddfea3d5dd7bdbef57560e80eb5d1d6d75affffbfffeab1f6ae0eaeb75bbbbf6adbfea3b401dadaeb46d3ddbde803a3af5ff57eaebdeb8ebd6eeb77f7fb7bfec7bf7dff6ffbd5a0f5d7ddbebab5b32,
0x3bfdba0fbfa37b01bb46eddbabaddf7beaebef51fd7ff56bbb5ebf7eab7ac01d7befb5d6dfaffbd5b63b4075b46d3ddbde80038fa8ebadf5f6b5f7df6baed7d44ddeaebdeb8fae8f5f7d5aed626dd6efeff6f7fd8ff7dff6ffbd5a0f5d7ddbebab5b2c,
0x3c07df7dbeaf7fbfebfed5d5b3c7837abfeffaadb768ed6d1b7b7bd777bef7d5a37db6b5b28,
0xc6e80003a31efdfbd7fd560003efabadba375adb5d5b7fd5db40075b46eaeec01debaf5680f575ff5bf77ebfeaeafed00075efd5fd5631bdfabbbd5daf5eddf7aeef1dff55bdef7bdbdfead01d1f6fb6fab5b2d,
0xc6e8027a031dad756beb580009ed01fd476d758dbb7b5dadb59269bdedfd77df506f46e3edbaffbfeeac1fa93dedeb7b01b7ffdbfbffeddedfbbdbfffdff6adb768ffffbdf56d1b7b000000000600375ebdfaf7bd0001024da00375ebdfaf7bd7f5fff57fd580ebb5d5a6f5ffa003ea00ef68dfff56baefadafed1dd5afa8ddf7dbbfefb7fbf56db7aeefbd7778eef7ef7b7bfd5a031f6fb6fab5b33,
0xffd7d68feafad7bad7d1fefe8d3d7deaf7d77adb7500747fd5fff7f5683b77aba37dfd7ff7ff576affeffeffeffeaffd6fffbffefed7beafad1fbf7ed5d5eb007daeb7d5faeafabac768000e8ebae8dddfd7fddfeffaaeb7d46d3eae380ebedaead7d7fd6fafdb7a00031b757ac76bd6dbfea0376bdaf7eaebb5ddaf7ae00ebb5eb77d406ed77abaded7aefeff6f77fb1f57ad7d6bdf7bfedff7ab41eb406fd6befadbebab5b2c,
0xf01f6badf57ebabeaeb76800c7d5ebff5ff7fdabadf51b7b7bd777bef7d5a37db6b5b2a,
0x7f6d1d700006df407fd51bbe3fdafd500007f55baffbfeffffbd51e80dd776800003a03a0faf6bbbdeeffbfbeffbfbeffbfbff55f5f5ad075d775bea00ebaea0eed7f7f55a3ebfed6000e8eef8ed7f6bea00ed075d7badeffabf7d5bddfd4000746fbed075d76e8eedf7df5f5750077a0e80e8e8c7faffbfeeac1d75dba3adebefbedf5dbdbed5ebea3ed6bdf56eea0027bfeffb7fdefbeafef5751f7ddf5f6bad07d6d1db63b603aeaeaeddbb6eafac6beadaedefebfbfafeb7db83e8faeae3aeeddea36ead3f5eafb6b7b5ed47dfb5775001d1bdaf7560000375d5de80c76bddbab7d5af7dd7d7ffdfd400007475d7fdff7fffdff7fdffff7fdff7fffdffaadfdf7da0009aefd5bbb41fd5fdfd568fbfafeddbb7bdf568eda3bdb1ded75756ed31,
0x3183dafd5bebed7bfa0f47ff5fd6fabb76d7747aefd756f5803efabb5b18dd75aead8ebada3b6d01d6d1bb571aefb75d7b7a03776bdadb7b5d8f5f57df5776f5c76bb5dbad7daf5dfdfedeffb1d5dd7bef7fdbfef5683baed7ddbebab5b2b,
0x7800fad1befb41aebb747631bbaeedf77fb7d56b5b7df7d7d5ea0f57a3b580e8e8c7faffbfeeaebadda027ff5013dff7fdbfef7df57f7ab751b7b7bd777bef7d5a37db6b5b34,
0x3c01f6baeb6ebaf476bed683b56ead6daeadb768ebad1b7b7bd777bef7d5a37db6b5b32,
0x78009d7475d7daebaea0fd7dbab5d6ed0000400f0001003dffff575defad751b7b7bd777bef7d5a37db6b5b28,
0x37000007df5768edd75d77befad1daeba37575ac7d75a0c0768ed18ff5ff6a0f7dd5b7d77fabb68000ebdfdb5d6ffb6aebaf7f6d75d6bada3aeaeedef5ddeef7beaea03afb6d7d5aed2c,
0x3debbd75ebf51d5f56fd76bd7aeadeb001f7d5daeb63a3aeddbabbd7fdab6c7680eb68da7bb7bd1d5a3df56f58f75baf7aeeb7adbdfdef7fd8ff7dff6ffbd5a0f5fbbebab5b2a,
0xf01f7d5f6d6c6301d5d75d7dabfed5b6ed1d6d1b7b7bd777bef7d5a37db6b5b27,
0x7fd5ddbb7eaeaf8f6bb5ebd756f5803feffabb7beaead0c375ffff7fffd56d8ed01dada369eef7a36f580fb5bbadd7bd77583efab6dbdfdef7fd8ff7dff6ffbd5a0f5fbbebab5b2a,
0x7803befd5d76b6ed76bd76baeaebad7feeadb768ebad1b7b7bd777bef7d5a37db6b5b2d]
def ordinary14 : List Nat := [0x780fbeafb6b6cdbbabfed5b6ed1d6d1b7b7bd777bef7d5a37db6b5b28,
0x1e00ebed5d5d7daebadfafb756df6bb68eb68dbdbdebbbddef7d5a37db6b5b34,
0x1fdb5c07daeb6db475757aeadb1d6eea3ada31bb5da9f57b6b5dbb7475bbdfd7f7f5b7776f7bead1db5dedbab5b2e,
0x1ef6bed600003ba8d757befaa18daefaddafab07d75affbfeffb56dff51f5aeda0003fbfab68dd5d13af6f6adddbfed1d76bed6bfd443eb41db475d5deadd5b76b6f5f6d7bd7bddedd7fdbec6bbeef7d5f6a00f6bb6bfdf5babeaeaed2b,
0x751ebabfc6eeff7eaf7f5000074600c76d7ad6eafa8fafffff51bad7f5a3eac76ddefabdd1dfbfab1ba003efb7dfaa0eeddb5bab5dbeb5bdfb576b006eaebed75d6fd7dbab6fb5db475b46dec07af5d6d1ebb76d7db76bfb5f7d1feffdadff6b6f5ddf7aeef007a3d7d1ebebeb5ff5beaefab41befa8081bfebfeb5f576b5b77bdef7b7bfd5a031f6fb6fab5b35,
0x1e03efabedadbad68dbbabfed5b6ed1d6d1b7b7bd777bef7d5a37db6b5b2f,
0x780000ddaf47df575bd41eaf5ff6ad75bb4013c1d4f7fd5d1ff5ff6b7b6bd46dedef5ddefbdf57501bedb5f56ed2c,
0x1e003efabb5f7d683a8dd636375d680e8ebbfebfed41dd46fa83ada3eb756d756b7d7d5da3ad7ad6b7faeb68eb7b7bd777bef7d5a37db6b5b31,
0x3f7ea0ea9bf6bb5ebd77ac01f6badbf5d5b63b4075b46d3ddef47d6f5eed6def5dd6ebdadbdfdef7fd8ff7dff6ffbd5a0f5fbbebab5b28,
0x780fbeafb6b6cdbbabfed5b6ed1d6d1b7b7bd777bef7d5a37db6b5b28,
0x1fdbbaed1bfb6d0001d637d410eadadd1efdaf6800f5d7ff7ffd5d756fd7fffffdffffff55b6ed7beb475b46fbfd7abbb001b01dae800f7adb5a3dbd1bab5f57dfd5bb75fd6d756f5e3dd7bea3bac07b5bbdf7dfbed7bef7f507b413ad7deb1ddf5d5adef7b5ff58eeebbefbed7dfbfafeb7ffdedf7df5ebdbbc1c7bebabbda3adb5dbbdef777dfd7f6eff5680ed07b6f7d77db6fb6fb7ab5b35,
0xfdefd4001ff5fa3776b463eafab7ebfeeaefd7ff5df576edaeebf7eb5bd600fb5d6dfaead8eb6d1db680eb68ddab8dddb7b7a0d7d7da3f76bbbb5f6bbb7aedba3ed76d7daf5dfdfedeffb1d5dfbef7fdbfef5683baed7ddbebab5b29,
0xf7b5f6b00075a030759dbbdf7bfeaf5dbaffbd583f476fab77daddf7bbfffdffff7fffd56d8ebb407df56d1b0013ebfeffffdad6eb5ddbefbf57ffd7ffd56ef57bb7fda3b6b7d5debaf7af7bbdb7fdbec7beef7d5a0f6bb5fedbab5b31,
0xdc0007bef7fd5d756fd7fffdffff55b7fd5db40075b46eaeedef5ddeef7bead1d7db6b5b28,
0x1e003efabedadd5b1d75ddd5ff6aefafabb41bbbfabada3adedef5ddefbdf57501bedb5f56ed2c,
0x1e0003ad07bea3ed75ba000df51beb7757507eba80fa34de831b6ead7db6beaed006fe027bfebd407475d63fdff575edaea3bd5af6f7aeef77bdf57501bedb5f56ed2c,
0xf007df575dad8fabaf5f5d6bfed5b6ed1d6d1b7b7bd777bef7d5a37db6b5b2b,
0x3c01c6fd6ffbeffabbdf57d5b6faa186ebfeffffbffff55df576beaed000000001b00000138db00000001000204f1cdb6bffffffd4400e077c075b73aebf0001003dffff4777fbfdffff7fffdffff7fffd576b1fb6fffffff7fffffffd56fa8fab7b7bd777bef7d5a37db6b5b2c,
0x3c07fdff575d5bf5ffff7fffd56df6bb68eb68dbdbdebbbddef7d5a37db6b5b28,
0x3c001f401fab5f571f5fdf68ec76b5bdbaffbd46dd74768dadd6800d80dd75affffbfffeea3fed6b5dafaf7d5db41ffff7fffdffff7abfffef6b68fababdbdebbbddef7d5a37db6b5b2f,
0x3f7ea31edf51d6f76deef576bd7aef5803ed75b1dd07576b5d75aeadb1da03ada369eef7a36d7d63df75b5ef5ddf6b6bdfdef7fd8ff7dff6ffbd5a0f5fbbebab5b2e,
0x10f5c0076a000eb400075aed077d5f5b407ebea3dabb5dd1df5dd5bb401b01b7575d7d7dab7076d75f56dd75f7d476a0fb56f57baf7ed7fd5dabdf75b5d7b5776fed001d7da3d7475f6d63a36b7aebab5b68fa31bbfebab75bb47fdbbafbead1b7b7bd777bdbafabd741d78ebd46d77afbd7f7aebdedef76ffb5f7bead18fb6ffdad756ed34,
0x3c07df575bade8eb77577ab5b6bfed5d75bb4013c75aebb5effabadd1b7b7bd777bef7d5a37db6b5b32,
0x7bdafb5803fbfabedadbd5ddd5fff6adbed1db5db4075b46c007501dabb7580eaeb075d6e03abac1daeb706eb4ddbb0603bd5d75bab075bad707583ac75775aded5b5aeebbad8eb5bbefdffbfffd46d7bd5eedff680000eb401d68ed75f7d5debaf7af7bbb7fdbec6efbbdf575007b5f6bfdb757d5aed34,
0xf01f6badbf5d5b6ed1d6d1b7b7bd777bef7d5a37db6b5b2a,
0x76803fa3d1b7eafdb46ebd7f6d7dab800009375a3e8dddef580fb5dbb5dac06eb5fd47d63eb1d58f5bbadd6b5efdfbd01c4eefeafb5d7d449f5bab5dfed07fd575d7de831deafbeadafabed75bb775a9b5dbf5f7da8e8375f7b75db1a7adbebbed83775bdbeef7df5ea000eb75bd751befb5d7d5f57ebfeffdabeaeba8dd6b41dd139febed7dadaedb4077f013dff5ff7fdabadf51bb5776eedebbbc4edd53aa6dbfeba83d5d1bdb47d01f5db7dadb6e803af5d5d1d7d5d6eb5f5006f68ebeafbebed8eeb6dd7aebafbdfda0dd776ebadebdeedff6bbdefab4768fb637fdad756ed34,
0x780fbeafb6b6c360dbabfed5b6ed1d6d1b7b7bd777bef7d5a37db6b5b28,
0xdc00000181bb47dfbfabedadd41d5db577757ffdab5d7fd5db400000600c06eaf47deedf7fabaf6d751babbb7bd777bbdefaba80ebedb5f56ed2c,
0xf0001df7eaeb603f5ffbab076b6031daeaedd58efbf575faf5dfeaeda03ada3b6d1defaeb5d5ddbdebbbddef7d5a37db6b5b28,
0x3fbfbb5f6b00776bb7beafb6befad1aeb1d6d1ed63d6d6ed47d41ff6ac1ff6adebdb6fdab7affbfeabbabaeddb5adf5f5075da000306375f57befbf7abada3ac00060c6eb7befbf7ab41d7d6d77a8031ba36ffb56bef77bfed5bdf563776fab7daebad76f6d76f1d1fab5d6eaddafabbfd5b8ddbc71d6eb76b756ed7d5f56dbeff6800818df5d7d5debaf7aedefab077beaebbdadf7f77f6dfff7fb7d83777bbdf56836dda3b5ddb7edbab5b2f,
0x3c07df576b6fab7eaeac6f5eb5ff6adb768eb6d1b7b7bd777bef7d5a37db6b5b33,
0x1b800000000f5aea003aea3d5b6ea3babafefeaed74076babba80f575d6bedfff6a36bebbfd5db40001f6da0f5efaeb5db5800c075bbeeadac1daed756ed756d7da83aeaed075d5daeb7fd40007da800fb575600031b7d47bea81d47beaf0063ed5d5037abdffff575efbf5aea3aeaeedef5ddeef7bead1d7db6b5b35,
0x7f6d7001f6bad83f5d5b6b6df5ebea000ed1f5bd6fa831f577aeaed7d77dafabba83ada3b6803b76d7bd75dbea03ded77d476dddf58ed6dbed6efab71b76d7576dd83feb5df5775efada0ed8faeaedbdefafefebfadf6efab6f7bead1db5dedbab5b2d,
0x780e3aebadfdfdaddaeebeac1fafffbffeeadb768fed6d1b7b7bd777bef7d5a37db6b5b2c,
0x1800902780378efdf9dfffc7fffbfffffffea3d47fdffff51835df7efdfaa000c1b1eb68edb7676ebbea3afefbedeaeeb5ebd7d56f580003adb40637bfe368c759efbfeaef7d5ffbfab430dd1d7d78dfffeffbfffeffbfffeffffd56d8ed01dada369eedef41bbfd63e3dedebfeaeaf7aefac7bd6d7bfbfdbdff63fdf7fdbfef5683d6fbbebab5b2f,
0x3c007df575b1faffb56eb6dff57683adae8dbdbdebbbddef7d5a37db6b5b29,
0x3c0001b1ed1f6badd40637af5aead75bb4013c7fbfeaebdb5d46dedef5ddefbdf57501bedb5f56ed30,
0x1fdb5c077dfabadbaebd7feeadb1b7751d6d189d4ebdb5aeddbdb5defebfbfaef76f7bead1db5dedbab5b2d,
0x1fdb5c07fdff576f7d5d5d7680dd50dd7fffdffff55d758eb7750001b03bd001c0fdffff576b7462753af6d6bb76ddb5defebfbfaef76f7bead1db5dedbab5b2c,
0x3a89efffa3adddaffb5dda80003018f4751ef7df47fdffb7d683d1ebafdfaafed75ebd77ac007df51d1babbb5f7d5daeb603ed476fb5ee8eb831d7d44ebebedf6d7ebfed5b63b4075b46d3ddef476fbd6d7bd7776bdfdef7fd8ff7dff6ffbd5a0f5fbbebab5b35]
def ordinary15 : List Nat := [0x3c07daeb6f57aeadb768eb6d1b7b7bd777bef7d5a37db6b5b29,
0x3f5bfd75887abafadd0007463ad1f7adddb449baf5bded5ba80fb5d6dd7aeadb768eb68dbd800dbebb4001d006dbebb5dfe80ebbed6b6ebafaebedbd77d6ffefea0d600c1bbb5bf6baeeffffaddf5fdfd7f5bedef5dde0f5afb47ef6add777ef7f7f5ddfead018ef6fb6fb7ab5b30,
0x78000377bef8f7df6fbfdeaf77df6fbd5ff6ac109b0636eaffffbfffeab01dd46ebbb1db1b6faedefbed5d5f5ebeaed076b68edb5d5ddbdebbbddef7d5a37db6b5b29,
0x1e03ed75b75f5af5d5b6ed1d6d1b7b7bd777bef7d5a37db6b5b30,
0xf01f7d5d6dd75ebfed5b6ed1d6d1b7b7bd777bef7d5a37db6b5b2c,
0x7ffabadeeefd5ba00fa375ffad7adafadb401f68eb75a3f5d5d76beaed075d7fdad1f56f60e8eb741ebebd075f5bb5ebfb5ddebbbef5dde0f6ef7ef77bfd5a031f6fb6fab5b28,
0x13d701da3f6b407eb5d0063b5a3a3befdad7afed001d1befb5d7d460ebafabd1baf5ff7fed46ef5af5f57683ada3b5bdbdebbbc77a8def7ab6dc1d6ef7f6ddeddef7d5a31f6ddaeadd32,
0xed7001f6badbf5d5b6ed7beb475b46fbfd7abbb7df7d7af6ef77bdf568ed7db6b5b28,
0x3ae000c01375d5efbb3bbeeef7fa800c6ebdeef886eb7df7edf7fbff6aead081b06036fb57fffdffff55b0001d001d40375affab5ed76da3b5b46ed5ddbbb7aeef77bdf568ed7db6b5b2f,
0x76b800ef7d5f6d6df75f56ebb57fdab6dd7beb475b46fbfd7abbb7df7d7af6ef77bdf568ed7db6b5b2b,
0x3c0007ba3ed7d47f7f51d1bb5b5fdbb5bb5d6bd001ff6bd6bd7dfdd750741d01beb5f5adf5afbd6beb5ebebf41d1d6babaf5fff6add6ed1ff6eebfead1b7b7bd777bef7d5a37db6b5b2f,
0x3feddd01ebeb007d5f5ba03eaeb7d7d6ef5b7d6faf75ff6affaa0f47aeffeafda800dd031addb8dbb7dfdf75f7fdfffdffff5da8d6eeb6bfb575ebd77ac001df75b401bbd9efbbeff5006eeb6efbbbfb7fdffb50756d1d6d6d075d6fab6bebdff7ff7fddff7faeff7fedff7aead426c18dba8000e836fb56d8003bab689d7d5d1b6b7d5b746ba00d6daebed5b407abfab5dbb6dbaee9f6aebb775b6c4ddbdde80e0376803aedc075d6bdbb5ffff7fffd56eb1da00db1b75b5edb5efbfadaf7df7efbfffffffd7fffdffffffff5daffab46d3ddef475bbeb6bdebbbb5efef7bfec7fbeffb7fdead07a000ebb1ddba80ebb04dbb6fadefbfbd40746dd001b46dd741ebed776ddefbdf75dbdf7f7ddffff7fdffff5dbdf7f7bfebfeffffbbfedf77d5746fbbebab5b38,
0x1e003ed75bd41faeadb7b5dafabd7d5da0e80273fd7fdffff56f51edb5d5ddbdebbbddef7d5a37db6b5b29,
0xf001d18f80fabeafbb46ebb75ff576d75f5d680c6ebad1f5d7afabfefaf7fdf7a837aeb5aed7d5da0ffbff57df56d1f56bdbdebbbddef7d5a37db6b5b2c,
0x1e00fbea3ad831baeb5ff6adb768ebfef7ddad1b7b7bd777bef7d5a37db6b5b27,
0x74007d5f46fea8ffebfffab5bfdfeab74010f5f5f7d5f6feddd5637bdeaeda03ed75b7ebab6dda3ada36f603aeb7576b6f41d6ed136d6b6fabbd75ebfb5ef5ddf7aeef07b6ef7ef77bfd5a031f6fb6fab5b2c,
0xf01f6badbf5d5b6ed1d6d1b7b7bd777bef7d5a37db6b5b28,
0xfedae00fb5d631db476b5eba8c1d77aed75d7afabeafb5bba83ada3eb6bebbb7bdad76edd76bbdfd7f6ef76f7bead1db5dedbab5b2d,
0xf7bb5f6b0007da3ad8fd756d83abd7d5dfd5ba3aeefad01d75a31de7b7dfebfedd40775f57fdbd777add7fda03aeed600f6b46eddeebb78f6dddf5ebeef6f7b7b75ff6fb1df57d6bbeedff6efab41f6d7680306f5d401f41f5fd5bdf5b58f75fafdf5bab5b29,
0x1e003ada3ab5fe3ad7bfeaed7d5bebad7fdffff7fdffff55b6ed1d6d1b7b7bd777bef7d5a37db6b5b2b,
0x4f5c00001da3b460eb13b77fa800009307589effd5f7fdf7fdf7fd40000077f57500077f575018086dac76b4000077d5d4001df5750076ac07560db58ed7575d6d1d47539fadb5e24f56eb6bdd6daffff1ed5ed5efbfffeffbffff507baf83a3adf7dbfebfeffffdffbffe80f7e3aeb7df6031baf78ebaebeef6ffa3ac7ae3b1d5b4e35b7aeec18ec71adbbb75ef5bf5bf78e3ab8eaf6eeeeb7efdfeeff7dffff5ff7fffeffdff7fffeffbffff7f7ffd7fdbffed7fdff7fdb7df757dff757db6f6aed74000775007b6d634626375bea3bfabb4075bf77bfa89ba8000dbbaeaddb6ba0d1d13af475ad77a31d777b6f77df7dfc43d1375af7ec6eb5bf6fb7d1bbb77bbdfdfdf7fd7f7fef5018eb1f7d6fb75bdf58d746ebddefdff7ffddfefffbfefffafbfefffbfb7ffdffffbfffff7bfff6eb5776f6a00e8eb75b6b6026ddbbfdff5074603df7bfbf75ffeaba3a0f6bbeaea3b75789daedadd6f8e8ed757addf7dd7ffdfff5f560ddaf6c76375d7d6b6b6b75deebb5ae375b76fbbddfff7dffefffaebfef6fb57dea3affffbffff6dafdb6fdb6f6affbdb6eebaf5fda00c13b6bbafdfda0ddaee8eb5f5b5deddfdfdbeaedbbbbfdd41d7d5adb4001b41b4180d7582137576eaf7bf5fff7ffdd5db7dd5d6bb40700001d01d130001deb401ff6afa8ef5a34f5eafd7faced7afb5fe24e7fbfeffffa375fffeffbfffeffffba8ff7fdff6fbed7d4013c07575df501d763abaebad76b6eb7d5baefab7fd7fdebed7f6dd4756f6f7aeef1000fad7a80f4006d77d58c7ad63aeb77afbf51f56757f8ebd5efbfea3fef55ad83d7dbfb751f7bfb6f47d51f7bfb6ef6ef7bead18fb63daeadd34,
0x1ef6bed600003daf5badddd1f7d5f6d6ea0cdbbabfed5aeb1db5da003ef76badddef7fd5d7b6ba8d83800ebdf7dbea3ad63adddadd5b5da9efbed7d5f56df575ddbfed075ddaebda0c6ed1dad75f5beafb5ef5ef77b6ffb7d8eaefbbdf57da803dafbeaff6dd5f56ed35,
0x780efb475f6d6fd1d689effaeadd6ed1ff6eebead1b7b7bd777bef7d5a37db6b5b29,
0x3c0006fbd6f7eefbbf7f51f6d7560eba3636eaffffbfffeab1bfeaeda0ebb5a0dbdbdebbbddef7d5a37db6b5b2a,
0x3eb6bb57fe3d77fbfeb44fbffabf7a8000ddf7affffaea0faa6fabdf5fdeaed7af47aef58003a04f7fdbfdff51d6d7d577d7de37fd6bbbdeffffbfeffbfffebfaac63bd47fdb56313018f7d5ed007d7dab18fd4007efbf7dbfaac135b06f1c6fabfbfaac63b7bf51dab1f5137fd5f018edf57f7ad6f7da0dff55fb400001d5b7a0f6befb401dfff5004deb50c00043c3ffaa0006fffffaffad741803b51d1ba3b475efe80ffffabeaea31f57a3a0f4013aebfea37d5befbee831b475aefebefbeffafabdfb1efbedff5d5bdff5f7df6efabfbaead7eafed004f5a377deffa8ef7d5f7dfdff5d5a861ba0003eb5a3ad8036d1d6c6e83ad1d8ddd3b75ad6eef5ffff7fffd56eb1da03fffeffffaeed7d5a369eef7a0dd7fd6ffadaf7aeefadaf7f7bdff60035daeeff7fab83b7fabeff5affaf7d5b5a024c1ff7fdbd5603b1f51d5f63badddeb4071bbafdad701ff5707d5f5afbeadad626fadf5ea9bdac1e826ead7defec06fb5137ebd5ed1db5bd6ed60375ba8eeac6dbb580dd6ebdddf7a0375f476d76eb5ddae8003a8c6c6ed6ebdafbed5efdfd501f5ad7dff57fd6fadbd7b7d7bef47fbeffb7fdeaffaa0f406ed6fbbe8c26ddeaebb5bd75756ed31,
0x1e03efabb5bad7d75affb575dafabb41d6ffb568fab7b7bd777bef7d5a37db6b5b28,
0x3c07df576b7d46375d6babeaeb7683feffb7abadf51b7b7bd777bef7d5a37db6b5b28,
0x3c01f6bac63aebd751baf5f57683ada3b5bdbdebbbddef7d5a37db6b5b2c,
0x1e0003ed7ad83f5d58dff576d075d6836f6f7aeef77bdf57501bedb5f56ed2c,
0x9eb808756d7d5aeb60fb6b001da0eeb76dd77ff543df51f7f576ba03eb1d5edd5debafedab121d5b5ff5189eeef7beadf51dafb575aeb75ebfb407adf7d47db5f7d6b66c6dd41d1d8ec6c6ff5ff6add6ed1ff6eebead1b7b7bd777890efa936d6dbd75df7bfb6ef6fbdf568c7db000000006e8ed6daeadd2e,
0x27ae0cf6b1ed6c1e8036edadebdae8ede7b5ff507bb6b75ebfb401da37df7d5dafab7d75affbfeffb56dbb475b46dedef5dde27fb5b6f5d76bef7f6ddedf7bead18fb636daeadd28,
0x3c01edebbdf7d5f5ae0deebedf6d7d5833b1ffff7fffdd5b6eaffbfeffb56dbb47df56d1b7b7bd777bef7d5a37db6b5b2f,
0xf0007df576b63ebad7fdab1bfeaeda0eb6836f6f7aeef77bdf57501bedb5f56ed28,
0x780fb5d60fd6baeb6d7507d75afb6beaed001eabada3ef56bdbdebbbddef7d5a37db6b5b2d,
0xf01dfbfabedad8c63746ebabffed5b6ed1d6d1b7b7bd777bef7d5a37db6b5b27,
0x780fbeafb6b6cdbbabfed5b6ed1d6d1b7b7bd777bef7d5a37db6b5b28,
0xf0007daf5b07ebab1bbfd5db41d77b5a0dbdbdebbbddef7d5a37db6b5b28,
0xf004dadd5ded5f6bafb6bb5aef41bb513dff5d5d6bb5f57683adff7568fab7b7bd777bef7d5a37db6b5b2e,
0x1fdb5c07df57db5b66c6dd5ff6adb01bdafabaeb6eea3ada31da0ef5eb43eaf7d5d6fa877d7edab5dbb1d6fb6bbdfd7f6ef76f7bead1db5dedbab5b28,
0x3c007d8df68eda00ef5b7501bab6b6ebd5dbc768c6f477ebdf57c06ebfedf6df506da0375eebef6fb6befdfbd583ae8e8d803afadeb1b7da80307fabeb7d1bfec6ffb1db7fdaff8fd5b7fdbedfb7bfefb7fbfeffb56dbb47df56d1b7b7bd777bef7d5a37db6b5b34]
def ordinary16 : List Nat := [0x40fd75b6b6fd5d7ab80c7fd5ad0751ff56b47d1d7b58f6d6fa000ec7bf6b41daf7d5ff7fd5a249f56d00757d476b5dafb5f51faeb1bdac7dfe89d4ebdac7d7b75bbd7df683b5a3ad077ed6fb5a4eb5aeb5f577bfbfb501d5feffabb7beaead0f4775affffbfffeab6dda3b5b46dedef5dde03a09d1d69bda3feaffad63b7a3bb401eb18ddddbc007680fafadfdfdbffefee89b5ff6b5beff6fef76fbdf568c7db076ffb5aeadd2f,
0xdc0001d6befabedafbeb5b3636ea0e8ec76eddfebfed5b7fd5db40075b46eaeedef5ddeef7bead1d7db6b5b29,
0x780fbeafb6b6cd8dbabfed5b6ed1d6d1b7b7bd777bef7d5a37db6b5b28,
0x1e00dafb475f6d18fd1d13dff5d46ed7afabb41ff6f5f568db5bdbdebbbddef7d5a37db6b5b2b,
0x3ffbffab746ffefeadbd7aef5803efabb5bea3dba0eed6baeb5d5f5758ed0001c777feffbfedff7fdf575bea369eef7a3eb5d776bdebbd7bfbdeffb001badeda0ef6a3e8eb7b68fa375b7f7dff6ffbd5a0f47ebad6fbbebab5b32,
0x4eaed6003add7583aeb6f51f55df576aefabebeba0fd5fbebf5efd5eae00c0007d575d7b68c000777f57dabb76d7daf5b6beff5beb60276800e37fd5d53b404f5bfeaea9fb5b680eeadbbaeac7d1b6b5f7dfeb7dfeff7faffffabeff5b7afed401daed6bed1d7db5baebd07a3e8faeffaeadd6ed1ff6eebead1b7b7bd7778f7fffab6debbef7f6ddedf7bead180eafb6ed6daeadd37,
0x7ff7ff56fffbfab6f5ebbd600fbeaed6f57f5f5affb56eb1da03aed75febfed5bd46d3ddef475d776bdebbd7bfbdeffb1ffff55b7f7dff6ffbd5a0f47d6fbbebab5b2a,
0x780fbeaed6df5d6bfed5b6ed1d6d1b7b7bd777bef7d5a37db6b5b28,
0x1fdb47d7efd5fd5c01bb5f57b57d7b50001831d4efeb076b776000d6de8dddad8e0ed744d37b5daddd76ffaddbbf5fff7f5407df575b7ebfed5b6eb6daeeea3ada37475ededed5aeddbb77bfafedde09b583a24daffab75f6baefa0eebbfdfdfff7f5fff6bfb7b76f7bead1db47d5dedbaebaeaeadd2d,
0xf01f6badbf5d5b6ed1d6d1b7b7bd777bef7d5a37db6b5b28,
0x1f6b6baebed1db6f506741fa80f407463eafeaf7a3f6eddafdfaaefef57f5ffd77d5bf6d5ba0003fd58eb758f7efdebbfdabb6d007daeeb63bd756dbb475d68dbdbeb6dd7add74183ab6b076edf475badbebaf5f7afb5f6bd7f6bbbd777debbbc13dadb77bf7bbdfeafb50018fb7db7d5deaeaed2a,
0xeba3756dd40775d07b5feff547befbefdf7eaed7bdafdafb6800ddbdef7bf6bfea8ebb407daeb75adf5afae8ffab5ebabeaeb5dafa8ebb4007aaeb68fab401feffabab5defab6ddb5f57bb7fdafa80edd75f577dad8ef5adbbea3b6faddefbadbd76b1f5f6b7defed7d1dea0ebaf1b8faddd5bad75ebdef5effdabaeb5b7d6beff5beb6f7af7bb7fd8edeb7d68eb763eaf7d756ebdebdeeedff6fb0075e8fd5b77a3df74f7ddef7bbeeff5680ed7b475fedd7fb6ffb7ab5b34,
0x1e8000ed76b5f5d75dd1e837ff7ff55dffefeaed6ee80027daf7adfeebfdffb5ff55da03afb5d5f77d5dafab7d5dbd5d75afbfeeadb768eb68dbdbb6d76dadbfed6c71d5ddadd1b5b6daebedb7d63fdff7dadbd7f6bdebbbef5dde0fd5b6ef7ef77bfd5a031f6fb6fab5b2f,
0x3c01f6baed7abaebd1d75bebab75bb47440eb076ffa027bfeffb56f51b7b7bd777bef7d5a37db6b5b2d,
0x3ded7dac0007d01d776f7adef50776c6baef7df504ddafaf7b5f7d7db5f575007f5e8f5ebabfeffbfed5d5d6376800e8306fad6d6ddbbd6dddaeb600ea3a35d77f8d777bdd6ff7fd5fdfd5ff7fd6ba8d80003b5da00df51bb5d06f477abeb1bd7d6fadbeb7faffbd5a0063dafabbd7bebdf5f7bed7d6bdadeedff68ef58ea3ddb5baf7af7bb7fdbec7beef7d5a3ed75fedbab5b30,
0xed7001f6badd6fad7ebabeaeb5dafabb5efad01eabada3eafbfd7abbb7df7d7af6ef77bdf568ed7db6b5b28,
0x76b80000375b1f5e8fb47defabab1a37d5fefbeae836b5dda89b475aed76ebdbb5ff7ab01eaebad7fffdffff7fdab6dd7beb47dafb6b46fbfd7abbb7df7d7af6ef77bdf568ed7db6b5b31,
0x1fdb5c07df576b631baeb5d5b6ed7768eb68c00075b460edb76eef57d7fd5d60dfd58ebdbded5aedd8ebac758fa3d6dbbdfd7f6ef76f7bead1db5dedbab5b31,
0x7803ed756ebad8eba3ead7aeadb768ebad1b7b7bd777bef7d5a37db6b5b2b,
0x780fbeaed6c6375d6bfed5b6ed1d6d1b7b7bd777bef7d5a37db6b5b28,
0x1ef6bed603ed75b75d6daeadb1bb4075b46c1dfb5bddbfed1f5bf76b6f7af7bb7fdbec7beef7d5a3ed75fedbab5b2b,
0x27756b80ed7aebadddb5bb4075dd75f6fb75debabbb6b771dbaed71d5c1bb6bbfd41d1d5d1f5afab7d7daddddebfb501f7d5dadbaebebeb5ff6adb768eb68dbdbdebbbc0754db47543b6d7b6bd7f7fb6fb7defab463bd5d76afb6edaeadd2c,
0x3eed5da3abb5e80ee8ead6bb5f6af41fadbbdd7e3bbbeefbeeafda800ebdf560fab1af5fdabaddd01f7efdeb5da03ed75836df5d6b76af5d46baebefabeaed007d51d6ead1ff56bd83b076eec07d475b1bfebfeb44003beeafab7fd5dbeb7deb6f5fdaf7aeefbd77783db7def7bbdfead018df6fb6fab5b2d,
0xeb800ec6ebbdf7d5ebaeebea301d7affbfeffb51baf4001837fd5be835ff56fa37da803aeb5fbaf6bbfdff7fdbfef577d4063afad6fabb5daeed6ddedd756dd7d5db683ed6d1daed5ddbbb7aeef77bdf568ed7db6b5b2c,
0x1e00fed758c76bad7aea36f5f57683ada3b5bdbdebbbddef7d5a37db6b5b2b,
0x7df7defeed77b58000fa3a0fb5d6dd7aeadbfea00e36f5d741f47f50757daed7aed7d7d6bfeffab7af7d68000eb68df7efdffebfffeba80000dd75a9b7affb7bbd5747dbaeefaeb41ed6df0013feb5be27afdafbfd401d6803a3badfbeb7beac746875ebddf5f50075dbebead37475dbbe8ec747afdd5b69d7b7bda3dfbf7fbfd7fffd5ffff5eb803edad7d7bb76f50075a26fdf757b7eeadf6f7b5f7fadf5bb5f7efda0f6faafedf68eaebd7fdff507b5e8000fadaebeb76eb6bd6d1ed63dadf75efbed7fd4403bad24de35edf57dfea26fbedf7afb76befaf7d7a03ebafd5fa3afd01bff56fad83af5f5bbdf7dbefbef6fbefb7f6bffefffdfb7d83bfd6bbb7776dff6efab401fadd5a09bdeaffad76bfed5313adf5d5b7d5dbb5f6ef7d777d77df5bab5b36,
0xfedae003efabb5bd41fd7d6bfed5bbeaeed7d6b7d5ebea3daeb77507401831b7fd7fdab7a8f6d01f55bac6dbabbd47f5ad01b83d75d63fab76ebbd5e9efdababb76003d07afbea36eafb5defebfbfaef76f7bead1db5dedbab5b30,
0x1e03ed75b75e8fad6dd6eb5d5b6ed1d6d1b7b7bd777bef7d5a37db6b5b2f,
0x1fdb5c01ff7fd5dbdf57dbab43d1faeb407406ebd7583d6f7affffbfffeab6dd1d7768ed7d5a307dfb5f576ac6f7bd5afb6ec1ff7fd5756def7befbebfb77badb7bdf568edb5dedbab5b2f,
0xdf5dbaeba8fd76daef5bfeaf476bafeff7fbfbbfdff7fd501da8c1ddafd1fbf5d58dc7f5dadfd8dddd800ee8368edac1ddebfb76eeefeeffabfbffbfbffaa3febd58000da3abeba3add80df07d741d5efbefabffefeabac6dd001f7fdffdffdffdad07deadefae8f406ed1d75afb57beaf6d001f6bac7d75feb5f56fad1debabeaeb476bfeaeda03af55d6d07d5af60efabeda0eb7d5f6d00180f5dadbeba8c6d8eb6baeb5faa3aea7aeafa8376babd6b6ebd7575f5b6c007d46eadb7d077d8eaefb1edd401f5b7ebd7faffb577d60031f7d00018dff5137d5b7aeafd5f7fadff7adb6efafffbfabf7f6b6df7f5fdbbef5dde03e8f5ac7fd404f5eb7d6d1f47d1eb5bafb5dbdef7bfb7bfd5f6a0037bd7dbedbbd5deaeaed33,
0x7bdafb58000c1d10275c759b73fdff7fd47aeebb7baffffbfffeeac1b6daf47fffffffbfffffffeffffbfffeab6c6ed01f6b68d8dd6f5ed6bddbfed00013badfaddafa3b7bf577abd1bf5a26ff7fd7d6bedff575ff6afa8f7d75efae3df5f6edf5ff7fdd5eafac1fafadf75baf76b6f7af7bb7fdbec7beef7d5a0ded75fedbab5b31,
0xf001f6bad8f57aeac6ffabb683ada0dbdbdebbbddef7d5a37db6b5b29,
0x780fb5d6f57476bb5af5d5badda3a031b6ffaffb56f51b7b7bd777bef7d5a37db6b5b2f,
0x1ffefeffeafa80087ed6feadd6ee80fffad76800fb5d6c7ebab1bfeaeda0eb6836f6f5ebbb1febaddd76ffaddbd7f6bdbdf7aeef07feadb7def7bbdfead018df6fb6fab5b29,
0x37001dbd41f6badbf5d5b7fd5db40075b46eaeedef5ddeef7beaffb501d7db6bef56ed28,
0x13afab68f8fbf501bad775b7004da3adba0ebbed6d1368fadbaf7dfeb7d6fbd7f6a003aedf7df575dbdf56ef47ad7a0ebadd7d7fdff7fdab6dda3ada36f6f7aeef077b6bd7f7fb6fb7defab46fb5afb6edaeadd2e,
0x1e03fbfabb5b75d75d6bffed5b6ed1d6d1b7b7bd777bef7d5a37db6b5b2c,
0x1e03a3a0edf7df51d77befb7d5a31baeb41d6780e8e8dff5ff7fed5badda3fedebead1b7b7bd777bef7d5a37db6b5b30,
0x1e037fb6befa8ed7db5eafaeb47db5d4f7fd7fdabd5d6ed1ff6ee80ff404f7fd7fdabeaf51b7b7bd777bef7d5a37db6b5b2e,
0x3ffffefffffaba8090dc3e075bef7ff57ffdabab77407fd6bb407df57db5b77d5b1dd6dd5ff6adb768eb68dbd8ebbd6e8e80e8fabbb475b5f7df6a0df7d53ed5d1f6adddef56ebbb1f7d51bea3befaeadb77bb5dbbb7afed7b7bef5dde31bdb7dfbddeff5680dd5f6fb6fab5b33]
def ordinary17 : List Nat := [0x7ff7ff5ffdae83d7a38fbfafffb5d7daf5ebbd600fb5d6dd6b5ebab60c6daeb7b476da03ada376ae3ddef406f56db5f5075d6fadeaedf5dbb6bdbd7776d7bfbdeffb01ba3ec776b6efdf7fdbfef5683ba3db5baf6836ed6fbbebab5b2e,
0x1ffdffd583f5f57dbba8ebaedafafbfab6b775f7b6a037a80ffad7680003ade80c71edda00ee8dd6ef407a3aed6ec77eb3ad7bfeffaba0ed6deeefabfb6ebfef575007e8daffff7fffdffff7fffd57575bb400741d744ffaed7fdff6bed7fdff7dfdfdfd6ba8dbd8ebd07b768db7d6eebafbdf7dbedafaba003d5d01d75fda20018fbeafa3fd7fafed7f6f410efebffebffeb7dd7daffbfeefbef6fb6beabaf6000c777d1b7df51f57df76d7d5f57db6ddd7776f5fdaf6f7debbbdf57d5edbefdeef7fabeff6a0037edf6df577beeaeaed33,
0xf01fdaeb7d5faeafabadda0ffffbfeffffaffffbabadf51b7b7bd777bef7d5a37db6b5b28,
0xf7b5f6b007d41f7d5d6dfaffb56dff51d76d00075d747a3ada3751c1db5a04f7bf6bfeabddbfed768eaeb5ddfad1d7b5d8f7dd7fd5d7bd7bdddbfedf63df77bead07a8ded75fedbab5b2d,
0xf01d7fdff51defabfeffad686a75d01c75a863ad78ffff5ffff7fffd56eb768ffffb776bead1b7b7bd777bef7d5a37db6b5b2f,
0x780fbeaed6fbfeeacf7fdd1effbad7fdabbeeaeb7680037fb5ebd751faaebb5ff7fdbd5d6eb7751b7b7bd777bef7d5a37db6b5b31,
0xf01f7d5dadbeddbabfed5b6ed1d6d1b7b7bd777bef7d5a37db6b5b29,
0x780003efabb58f5001f6edd5ff6a31df6d6fa8f6bd7afbd5db401d1f7bb77fffaffbfffeab7a83dbeb6babdbdebbbddef7d5a37db6b5b29,
0x7800faed6df5deaf8efd757d5f77d476baebbb5ff575a00db80dd75aef5b6ffbeffbeffbabaed7d5da0fb5bfef568fab7b7bd777bef7d5a37db6b5b30,
0x1e03efabb5bfad6fad7fd6b1bd775affb56eb5dafabb4001f55ddafad768ed75af55d6d1f56bdbdebbbddef7d5a37db6b5b31,
0x3a00fd01c6ddf7f57ee0ee3bbefafbd756fb5be83b8df507fd57ee0fbf6adc7d5dd5b6faefddf7affbfeffb5018e8faeba0377077d5fdfded5f56e000e8e8fa3effa3eaf5d7d5e803aeadff56bed001bea00d63dd46c7be0f6bbefb5efbdff57afd75d01d1d1f47dff47d5ebafabd0001fd7471edd580fae8f6b0777afbd5eebdaeadff56bed7befdfb75f6deef5fda800eb75d75f77beaed7d463eddbabfeffbfed46ebd00741df576d7fffdffffffff55d75ddbebabac75df47bebafabb6d075b476bb5776eedebbbc1f6a0eaebadebefbed6babed5eda00ed01bd5fdfedbeddef7d5a3b5f6dafb6edaeadd30,
0x1fdfddafb5803ebadf7df56bb5dd7d583f5ff7fdff6adb07475d74768dbd477ab6ebdaebebbd7d5f56ed01f6b68d8fbf6b5f7fffadbbfeb6dbfed741d1d77d5f5b7beeb6f7aeefbfbbfb6fffbfdbec06deb6b7afabab777bbdf56831bdfab768dbbb7edbab5b37,
0x3c07fdff576f7d5afdaba0eba3deaeb5ffff7fffd56eb768ed00075a07af7fffd7fffdab7b51b7b7bd777bef7d5a37db6b5b31,
0x1e000e8098f7d7576b7f7f6bafa8c7fd6bd1eb6d7ffdfffb51baf5f57683ada3b5bdbdebbbddef7d5a37db6b5b33,
0x1e0000eba036ebd776a37df5dba8fb5d6ea0e375d6bab75bb4004f7bfd7fdaebdeed751b7b7bd777bef7d5a37db6b5b30,
0xf001f5d6fbefaa7bea375d775f5603f5ff7fdff6adb768fb5f7ddad1b7b7bd777bef7d5a37db6b5b2a,
0x3c075ea0fb506eed6003b75f6bafb68009bac75badf575dd76b7b5fbaba3d77dfab46ebd1ebdeeffaea3b5da0f1fd5bbead1f6d7fd5db400018d37af7aaeb683ef56bdbdebbbddef7d5ff6a037db6bef56ed32,
0x1e0003ad1d8edebdfdf68375ebaef75f51d680f6af5ffff7fffdd46d1db5ff576d01f6b7fffdead07d5bdbdebbbddef7d5a37db6b5b2b,
0xfedae03efabb5bd5f6edd5ff6add608631ddb5b7d6ed1d006031d5e0340f5b6b5e37bebeff5ff6adea300000075d404c01e8db7eafeaed77477b463a27537a7d7d5b7bdead76ec063afabbd77bfafeddeedef7d5a3b6bedbab5b35,
0x1e03ed75b1b1af5d5b6ed1d6d1b7b7bd777bef7d5a37db6b5b2b,
0xfffbffbffed6fffb5b5bba03ae800fbeaed6c71d401d5d1d5ba3bed5d76b75f6affb56377fabb683ada0dbdbafb5bafb5bc779ed7fd41eedb7777afed7b7bef5ddefb5f6bdb7def7beff5680dd6b6efb6fab5b2d,
0xfedae003abb5da37dfdf77dfea0db71b777bfdbfeffdabab435d803ab5d6dd5ffff7fffd56d8fad76800df56df575d75dbdd6fd6bb7babdf7d5d6eed1dada301f6b751d5a3affad6def7ab5dbb1f6b636ebbdf7beeadd6f7bfafeddeedef7d5a3b6bedbab5b2d,
0x40feb5a0fd5f575b80fbf6b6dac76fbf6b6dbdfdb407df576b6fb75b757fdab6dda3ada36f6f7aeef07bd5bda3aeb5fdfedbedf7bead1bf6dbadaeadd2b,
0x3fb6b80003a3b6babadf1fed75ff7abea0ebaf5ffff7fffed5f51d7476d1dadbfeffdaeefabebafabfeb47a3bd5aedd7d6ddbebabaddd407fdff6f575bea3bdf5a00f5eaed07aba3d77bb5debeb47d6c6eb7b6f7b7bf6aeaedd836bbd71f5f5ad7d7dabbdfd7f6ef76f7bead1db5dedbab5b34,
0x7beae00e8ebabed75f6d6fd1def77fd756dbb475b46dedef5ddefbdf57501bedb5f56ed28,
0x78003afbeaebb5af57a3aeb5b75d6faffb56eb768e8ff7fd756f51b7b7bd777bef7d5a37db6b5b2e,
0xed70007df507b6bb77bd5dadd6feb47d75affb57d6bb5f57df57beb401d75ebd75feffabd575d68fabfeffdffbd7abbb7df7d7af6ef77bdf568ed7db6b5b30,
0x1daeeb1ba003ed75b68f6ba03aebad7575d6baf7d683adb47d5ff5eaeedf7df5ebbbddef7d5d4076bedb5f56ed2f,
0xed70001d7af7befb750dd1baeaf6b7daef7df56e89d1bdbb406aeb47d6da3aed1b5ddbeed7dedf6d7d580ceaddd1d6eebed5ff7fdff6adb7daf7d68fb5dad1bfeffdffbd7abbb7df7d7aeef77bdf568ed7db6b5b33,
0x3ded7dac00004eba8fd6eafd0001faa0f57af7f506feddb407f5d6038ffabfabe3bd1f5dad6efeb5fd5f77d46ef5d775ff575007d5da0f5adaf5fd7bfefbfefbfeead758f6800027a04d77fd01dd756dede3fdff7fdff6bfb5fffdb5d46df7ed6bddbfed6fadf7adbdebdeedff6fb1efbbdf568ebdadfedbab5b32,
0x87d6bf57adc07d6ed13ad6bafabbeb76f7f6d01f6badbf5d5b6ed1d6d1b7b7bd77783b7b475dfdedf6fbdf568c6fb6edaeadd28,
0x7800e8c75d6f8f7df68375f576bbb75d775f7fab000768daf47fbfeffbfeffbfeeadb768ffbfeaead1b7b7bd777bef7d5a37db6b5b2d,
0xf001d603aeb75d6deaeef7d46fb689f4075deeaf7d7df7afbefbeabefaed6cf7d1efafb501d636ef475f6efb76dd76ebbbde80e8eedf4776fafb5f6f5ff6add6ed1ff6eebfead1b7b7bd777bef7d5a37db6b5b36,
0x3c01dfbfabac68fd7ffda8df5f57683a0ff6eadea3b5bdbdebbbddef7d5a37db6b5b28,
0xf007d638c6fb5fb501fd46d1c1d8eb6bfdbef51ec7defbfdbd763ead6dbbfbefa80ef7a3ac1d7ed7bd77dbddf7dbb47befbf7bfefb7fdeac1fb69eb6dd4768daeef68038c4d8e6f6fa8036bb77b47b00626c75f57edf51f7fdb1edd831edebdeeddfebfffeffffbfed5badda3ed6d1b7b7bd777bef7d5a37db6b5b30,
0x1e000c4f7fdff7fd4776bbaeb75d775f51d7a3b5badbebd5d5f6bf5a03f5ffff7fffdffff7fffd57fdff55d75aed7d5da000e8fad75be8dfe8def7fdff6bfaafb5dad1f56bdbdebbbddef7d5a37db6b5b30,
0x3a00ebebadeb6bdfa83abd4f68fa37daefafdfbf6bed018eb5ebfbfbdafef6bed5eae0000e8e8eedfb63e837d5b77aebf6c7fd5b7dea3efb53daeaddeda3b68dfb701d6f5d6f5b01d7d1beb5eb77d1d1d1ddbf6c7d06fab6ef5d7ed8ffab6fbd7df6fbf7ef6f6fbdbdf7df6f5fda80fbeaeb6edaf5ff6ad8f7f575dafafadaedb475b46ed5ddbdbd7778003eda26ededafb6bdb68ed7a02075756dafbfdafb5afb5d6b7f7b1ddebf5eafeff6ddeddef7d5a3b5daef6deafb60f51b1d6d75adaeadd31,
0x1f5bb5bba00ed76b5800fbeaed6c7d75affb5637fd5db41d6d06dedda3b41d768ed7bbfd6fbeeb7debfb5edefbd777beafabdb7def7beff5680df6adadfb6fab5b28,
0x3b5c13ead680000ddeb7af77d5d7476daf51f6aeebdae8edaeba800fbeaed6eadf5ad8c7b1edd5ff6adb5dafabb5efad07dfd7aaeb68fabeff5eaeedf7df5ebdbbddef7d5d4076bedb5f56ed2d,
0x76b800fb5d6eb5ebd7575d6baf7d683adead1f57fd7abbb7df7d7aeef77bdf568ed7db6b5b2c]
def ordinary18 : List Nat := [0x1e00ebbefb5d7d5bf5ff7fed5b6ed1d6d1b7b7bd777bef7d5a37db6b5b29,
0x4febffaaf5b80faddafd5a3bab6f7b577b5df5bb7bfb680035da3ebb7aeb7d7efefea3aeb6edbd7df576ed7d5ea00f5debbd6bffefffbffed5bbb6f5fadfbf7affabeaf5f57683ed75bfdd6ebaf5effaffbff6adea3db6babdbdebbbc1dbda3d1d5e8dbfbdbeddef7d5a31eb6d6fb6edaeadd30,
0x1e000ddefdbededf777bfd5dddbf6fbd5d5a1e83b5d6bfffeffffaadb768ed6d1b7b7bd777bef7d5a37db6b5b2a,
0x780fbeaeb75afd7fdabaeb5da0eb7568fab7b7bd777bef7d5a37db6b5b27,
0x18ffffaf50075a03a8f075a3ad758f75ffff547d680fa0fa3ad6bfea3febebefea3faffeadddbbbebfb7f5afdfaadd7ac00001d0075f6a37ef7fd5d8dbbdf57dfeffaeaefbaa19d740747bea3bafb47ae0377d4763d7763baebbbfeaeefd7fffdffff55f5758031d1cebafd7fffd7fffd6beb7d5bbb40001f577d5ebebefb7bd7bded5faed6f6faeaf6ebb407eaffbfedef7aa0275dff6bdae8ea0eba3b5fffd75fffe3fffdffff5ffff7fffdbd5ffff6eed7d5d7a8c001de3b89beaedbba8021dd7a8dafadb7bdead7600ffb7fb7bdea80e83adff7fd5ed747575ddefdbd00001bd1b4e8fade8ffff5ffff547fffd6baea3abb41ff5aeb47fd6bafad7d5f5aef577affad7aeb01da0fb5aed6ffab6ef7f5fd8ffad75afad6fad6ef5fd77ffdfffb7bbfd8f5dbd7bef7fdbfef5683b75a3b6bd76baed7ddbebab5b33,
0x1bbbdf57a00003ead803efabedad8e3775dd757fdab1badfffeaffadb40000757ea3afafb5efabbb47d7daf7d5daf6befb5075b41babbb7bd777bbdefaba80ebedb5f56ed2e,
0x78037daebb5bf46eddbaef5d5b6ed1d6d1b7b7bd777bef7d5a37db6b5b27,
0x3b5c00000741b75880010278ff7fd401e8ffff7fffdff7fd4eaebd7d7befaffffbfffeea0fb683bb5f6f7d5f6d7df5aea0c0d80dbed41de8eeb6fdbf6edbb7faffb57575baf7d683ad75d7dbedfb7aeeb5bdbeddfb7bfeaebdb5d46fbfd7abbb7df7d7aeef77bdf568ed7db6b5b34,
0x3fb68e8f5eba89f5ebd7f57001d1d1daed7aeddd01f5750747476f5ded7aec1f568c7d7d5f7abadeefefbf7ef5beb7ff7f5fff6a00fed758c7abd751bebea3b5d77683ada3b400078ea37eafea301fefbfeffba8c75ebbdfab5dbb7eb1d75b6ef7f5fdbbc1f568fabbf6d0006375d600dd75bfabffefefffb6ef6edef7d5a3b68ebbebaed7dadaef6ded6eaeadd2a,
0x1fdb5c007d7d7bfebba3eadf7df576beadf7aef5affbfeffb56dff6eb7d6bdaed63bdf5addb6edf6a3ada30001e8efbdac76b1badadafeac7df7d58c75feffaeb76ba893eb5bbdfabb577b6ec00068eba3d7756dda00ed1d7debef5adf7faff56bead135baef7d7dbdefaeeeff41d76b7a037d5d76b7ac1beadafafebd7fdaf5f6addf7dbdbbddefbd7f7f5fd6fb7756db7bdf568edb6bededbab5b2f,
0x3c07df576b6ebead75d6bfed5b6ed1d6d1b7b7bd777bef7d5a37db6b5b2a,
0xdc000075deefbe009eb1eb5feaffb56efbed47fd5f568003758fba0efbefa8fbeafb6b750676003bb6b5b757fdab75ff576d000077ac77afab7d6f4ed6dbbb7df57fdff7fd5063aefbefbefbed77fbfeaebdb5d46eaeedef5ddeef7bead1d7db6b5b33,
0x1fffdb6fffffb6daddd0007feb75683ed7fbeffaa27b5aed5da03efabb5b75d75d6bfed5b6ed1d6d1b7b1d7d77bea0031d7d77beaf6ef6e83ddaeb6df5d7776f5fdaf6f7debbbdd75edbefdeef7fab406fb5b6df6fb6fab5b2c,
0x7803ac757da0ebaebedadfa3aebd7bfebab6dda3fedebead1b7b7bd777bef7d5a37db6b5b29,
0x3ded7dac0000077fab475b75d68f5bdb7dbf56eed0746eaeb7df68fbeaed6ea009baed75db5da00ffffb576bed757ded6dd1d6ebabfed5bac7b4001f68375f6b63db7bdfdefbaffaac068fab75dfebbfdff6baed751b7deb5eedff6bf5bef5b7bd7bddbfedf63df77bead1daf6bfedbab5b37,
0x3c07dbdf576b6fbd77ad7fdff55b6ed1d6d1b7b7bd777bef7d5a37db6b5b27,
0x78000eb5df7b35efbbeff506ed6fbbf7b7d5d5821d43aebfffeffffaadd7afabb41dada3b6babdbdebbbddef7d5a37db6b5b2c,
0x3c07daeb7d5faeafabadda0f7abadf51b7b7bd777bef7d5a37db6b5b27,
0xf01f7d5dadb5f5d6babaeb5da0eb7568fab7b7bd777bef7d5a37db6b5b27,
0x7803ed758c7eba8c6f6beaed075b41debed7b5bdbdebbbddef7d5a37db6b5b27,
0x37001360368003b6b63ba03f56fd76b1bf7eff577fabe800eb7a0fb5d6ddebab6ffabb6800ddfabd475b46eaeedef5ddeef7beaffb501d7db6bef56ed2c,
0x7f6d700000007d0007a0f46ed1b75ffe034fa9dbeb03d6dbeba9f56035b7dfff577beaffffffbffffff6ad0ceba0ed6c75efade6dd6f7f9d7bb77fefff7fffffddbbfffffffffffbfffffeab6dd63dda3b5b460003b5da3adafb5d1bb7edafbd5fd6b07760dbb6ff8dbfdff57f558ddfead7db7603aadb076ef7befbebfb77bb6f7bead1db6bedbab5b36,
0x1ddaddd0010ded71daef8ed77df6b68e89ef7d5b5b01f7d5dadbeddb5ff6adb768eb68dbdbaedd0775dbaf76df7afed7b7bef5ddefdbefdefbfd5a0375fb6fab5b2c,
0x3fb6b803afbeaebadfaef7d756dbaddda3ada301f6beaed58fbd5d58ddfead76edd756dbb77bfafeddeedef7d5a3b6bedbab5b2c,
0x1d701f6badaf5bd1eeb6bd756ebdaf6bb6d1d7fdbab68ddabbb7b7aeef77bdf568ed7db6b5b30,
0xfaddaddd00000060c70638eebfeffffaebfdffff5d5e83fffebfffeb5f56fb0010cebfefffabad7daf7debd83b5c01de83aeba3126fac6b75febd5f7afadf5a003bb6edbabadaebddefa8fabb76d7daebb5db7d01c6fbdf51d747d6daebb7b57a0ebadd7abed6fb007aeb5dbb6bedf6d7a0fd6beadf6ebb5d75f6bdf5ec1dae00e8eb7d18ed89eb6df5feafbd7d6fad6c007daeb1baef5a3f5d5f5aeb476bedef7abb680009effabdabada0fab5ec075ebec6deebdb40775f5ff6aed000137ac04deb6daeb7d4076bb5bebd6fbeda03ebd7afb1eb75b6f75eda03bafaffb576bdff7feffdeb7fdeb7debfb5edefbd777beafabdb7def7beff5680dff6b5fb6fab5b2f,
0xffedb7ffdb6ebd7aef5803ed75b7ebab603af580d7fd5ddafadb476d001f5dda3e8fa0e8dd7af5a3ada376ae0c1c6ebd7ad7bbde83eb5ffabefabdf5776bdbd77b5efef7bfec76b77efbfedff7ab41dd1ff7abdf56d0075bd75b75daebaffadeb7ddbab5b30,
0x1ec06eaebd7efdfa83dfa9dedeaeeb776b7d5add001faf7d5a6f68fbedeae89fbead269bda0f7ed7f56243b5bd53d3dfb5ffff56bbda0093d7f7f575e83efabadbf5ff6adbfeaeda03efb5ea3ada375776003bd41df6efabafabafa3ebb5da000febb5ed7aeea003fbfaebbaee8ff1fb75d7f7ffddd75fdeefabfaf5ff575f47d76bb5f5bdf6b77bea0f6faebfeb7fd6fdf56ff5a3dc7beebfeaef7f5fff6bfbfaeefbd777beffabdb77bdef7f6f7fab407475f6fb6fab5b2a,
0x3c076dfeffabedaeadacdbaeebabfffeffffaaebad7683adb46b7b7bd777bef7d5a37db6b5b2d,
0x1e00eb75bbbb1deb75f5d7c7d6df575f77beaf76faeed7dfeac1f6edaf77bdff7fdff7fdff7fdab6dda3ed6d1b7b7bd777bef7d5a37db6b5b30,
0x7803feffabbdf568c741d7476bad7fffdffff546fafabb41dada3b5bdbdebbbddef7d5a37db6b5b2c,
0x3c07df575bea3758ebaeb5ff6afabadda0f7abadf51b7b7bd777bef7d5a37db6b5b2d,
0x3c07df575b7ebfed5b6ed1d6d1b7b7bd777bef7d5a37db6b5b27,
0x27d7dfa8dddaf5ddadeb701ebeb77defeda000ed0757f7f51dbab75fdb5fb57e8376b7b5fbffebab5d6ed1de8000204f1feffffaffbfffebabeaf6a36f6f7aeef07bda3dedfdedf6fbdf568c71b7daeadf6ddb5d5b2f,
0x1eb77401df576f6aebeaddb7b7b56c07df576b6ebaeb5ff6adb768eb68dbdbadba03bdf5d6eeb777fd75efaffffbfffeab75d6ebaf777debaf6f7debbbdeb7b7dfbdf7fab406dfb6fab5b2b,
0x207afffd41eafdfbf50007a3b7dab3b7dab3d4c1fffffffeadeb7adc07afbfd6fadf7bfb680fb5d6debd756dbb475b46dedef5dde0f7b46bfeadedfdedf6fbdf568c701b63dfb5f6adf6ddb5d5b2a,
0x1dae003efabb5b75ebd6bab6df6bdf5a3ada37fdfebd5ddbefb7aeef77bdf568ed7db6b5b2b,
0xf71bdafb5dafbd401dbd7df68ddaeebeac1faffbfeeadb768fb5b46dedef5ddefbdf57501bedb5f56ed2c,
0x777af5deb001efab5f6baeb7af5d7bebab6c7683f6b7eadeda3ada36fd5bdb5efbd1badb5d7af7aef5efef7bfec77f7dff6ffbd5a0f475db6b7ddbab5b2d,
0x3c07dfff546eef5075bea377abbadbbbd400006e8ebbd00637daebb6bafb6bfff5401fa3fdff5d5d5d6ed0075a0eb77faffb5d7fdb775d46dedef5ddefbdf57501bedb5f56ed2e]
def ordinary19 : List Nat := [0x1fdb5c07daeb6f6b6bd756db6bbb475b460fa3ed63ac768dd6bbfd5aeddbadb1d5d6fbfafeddeedef7d5a3b6bedbab5b2e,
0x3b6edbd7aef5803ed75b7ebab6ebda3b683075df57dadd0776eb6d7d6ebb68fa0eb6a1ebd7b68eb68ddabbf5beaeba0edd6dd75afadd76d07af6f6d7bbde83ab76ba0f7d6befabdaf6f5debdfdef7fd8eb77efbfedff7ab41dd1b68fab76baedb77ab7ddbab5b2e,
0x3c7fa8f7d5fb4007df57db5b19b1b757fdab1bfeaeda0eb6836f6f7aeef77bdf57501bedb5f56ed27,
0x1e009aeeb1c6d77beafb6bb4633df47bebed463adbb5dbdf5dbdf5d77affb51beaf5f57683ada3b5bdbdebbbddef7d5a37db6b5b33,
0xeedebd77ac01d7befb5db7afab1d75ebfef56d8ed07407d5bd75d76dd4ebc075a0d8dd7fd407da0fb5ebfabead1d13a9d075efaebaed6f7d7b51d76eda9bda3ed6d1b4c075df46ebaeedf5ed475dbb6a6f6bdf7a3af4776f5aed7af7aef5efef7bfec77f7dff6ffbd5a0f4747df56ebdbebab7ddbab5b33,
0x3fb6b80faf7df6bb6f5f563faffbd5b6ebbb47dada31fd471ddad77fab5dbb76b1d75befb5b6fbfafeddeedef7d5a3b6bedbab5b28,
0xf1ef7407b577b5d7b6b7b576befea03feffabadbf5ffff7fffd56dbb475b46dedef5ddefbdf57501bedb5f56ed27,
0xdc07df575b7ebfed5b01f5d4fb46ebdd7beafbdf56eadf575f5ae80fab1beadd58db7d47d1f5d7fd5d7b5ed76d1d6d1bfffedabbb7b7aeef77bdf568ed7db6b5b34,
0x1e00efdaeb18ed1b5eba8ddeaf5f57683ada3b5bdbdebbbddef7d5a37db6b5b29,
0x6e03bdf7df576debeac75baf5ff7fdd5b75ed76d1f6b68ddabbb7b7aeef77bdf568ed7db6b5b32,
0xfeda00f5fbf57ef57f7ab7fd5fafeae03feb77d134ebdaffbfffeabb6bb7fd6dbdfbfbffefebffed407df576b6dd75d6bab6dd7768eb68c07db68f5fadb6fd6fadbead3adeb471dd5aeff56bb76ed6edbefebfb7783affabdfb68360ebd06f5fd5fff7ffedbeddbdefab476d01bef6d75f6c7b5d6eaeadd32,
0x3d6daf7ea0f5fee3ba3effeafabdfb5fdabbd7f7f768ebed7ffdeda00000f001263fd01c76dbadfebab6bfa821c1e0fad6def5d75adaf7ff57ffd6d01c1dfdac75edf6aebdbed5bf7f6b7bed001ff7fd5d6c77affffbfffeab1bfea3eb76d0075b41b1fd6bb776dff683d1ddadeb63d6edf5800c4eefbadaebaeedfd5f51badfeaf5ddafab6f5dd6ff57d7adb7aeee003dac1e8eed6d75b777c7bde8efaddbbffaddf7f58edddeeffadb7ff7ffdfff6800f6ed747f6b07d5df57d6d747f6b776eb4df7df577aeefbf7f7f5fff7ffddfff6dffffff7fb6e83bbd75ff5beb6f7afefeefedbffeff6fb18faffa3c1e8ddff57b7d5fefba3df57beadf77dee87faddf77bffefffbbffef77fab407abbb5d6fdb6f7df7edfaddaebbbf6df7fb7ab5b30,
0xf0077af75beeb7dd76ddd7fd58f5d75ebeffbfab6dda3ed6d1b7b7bd777bef7d5a37db6b5b2d,
0x3c001f680f7bfad75b076b1b7ad75637fd5db41d75a0dbdbdebbbddef7d5a37db6b5b2e,
0x7803efabb58c7aeddb5ff6a31bdb6beaed075b401f58faddbeffabb5f7adbb5bdbdebbbddef7d5a37db6b5b2d,
0xf01f6badbf5d5b6ed1d6d1b7b7bd777bef7d5a37db6b5b28,
0x780fbeaeb7f56ebd7fdabfabadda03deae809effbfedff7ab7f51b7b7bd777bef7d5a37db6b5b2b,
0x3c01d6fbf50075fabb5ad7bebed5dad8003b5c0006ebad7feeadb768ebad1b7b7bd777bef7d5a37db6b5b2f,
0x3c07df576b6ed1bab5ebabd6bfed5b6ed1d6d1b7b7bd777bef7d5a37db6b5b2a,
0xf01f7d5dadbd46ee8ddd6bfed5b6ed1d6d1b7b7bd777bef7d5a37db6b5b2a,
0xf7b5f6b01f7d6b6bfdff576ebdbeaead0f47ad7fffdffff55b63da03dada36ffbd6bddbfed76dbfef5b7bd7bddbfedf63df77bead1f6af6bfedbab5b30,
0x1ffdffd583ab1fdbaeebefeadf5badd000000006bac01badf5007a0f47ad1eb6ef404f5ebaf5eebfdff5ff7a8df075badd5d7bedf5f6a3f57b5f51f5efdfadb5780003bafabfeb5dd04f7d757fdff5d777da37c0001ded68fd004f404f5ff57fd7afafaf7df5f51be3adebbb7d7da8fd5ed7dfeaffadafb40001c75d6fa37fdaebeaffdbbebeafbbea036df7d5f6ddaffab07f5f5afaf7fdf7fdf7fdd5b6ed1f6b68dbd83aebed6027bead800fbd6bd6c1d75f6b013df56defbef7affaadbafabaddd77bddf7f5fff6bfbfaeefbd7778debaf7d58e803feadebd1bf5a03bd7a37eb5ff57fd7abaefab7edbbdfbddeff5680ddf6fb6fab5b33,
0x1ddbd7a0f7af5aef58000ed180dea00ebab01d6b7d5df5776827578d78fabbe8eb758f47d5df7dfbf6badeef7fdf7dff541dda37df7d7df7b7f7dfd7dff77f7f7dff7dfdfdffaaddf5feadbd401d07683b5b7d1faafd5d7daeddbeaef7f7f7fefbfbfbff558f06da76b6cebed7adeffd5b7abeffff5bfeb6bfbfdbfb68003eb5a375f6bd746ed75f6eb77a0ff7fd75efaeadb1da0dd007be8eb5bd1fa3ed777d5d47efaa75edfabdb5bdbda8ef5ff568dbfae800ed5bea7da0f1f6bbedf5757d5ed6f6f6af7de8f6bd6fabadebb5ebdebbd7bfbdeffb04eaeadf7406f44deb071af7feafbd7ddedfec77f7dff6ffbd5a0f5d63aef7d756fbb07b77d75756ed32,
0x13deb5c0074637abfbfdb401d68df6bd75f6d6dd7a3fdff5d5b6ed1debead1b7b7bd77783f68debd6fb7dbef7d5a375bed8f6db5d5b2a,
0x9ef5ae0003eadbbb76deafeaf7fd5bebf6a3f6af57f7fb6800fbeaed6c06375d6bab75ebeaed075b476babdbdebbbc1fb475ebd6fef6fb77bdf568ddadf6c4e8da3aeaed6db5d5b27,
0x1ef5ebbd600fb5d6fabf5d5f5758ed0077fab6f5afd5fd6bea3b5edbdbda83deaeb7d46d03bf575daf7abfad7d5dbdabdf7a03beadd75ebdebbd7bfbdeffb1dfdf7fdbfef5683d1bb6b7ddbab5b2a,
0xed701f7d5dad8c6ebd75eb5ff6adb75db5bdda3ada31da3a38eebbfd5afb6ec76bb580ed6ef7befbebfb77bb6f7bead1db6bedbab5b29,
0x3b5c075daeef7a83efabb5b7d75affb56dbefad1d6d1bfebd5ddbefb7aeef77bdf568ed7db6b5b2b,
0x1e03a3afcff7fffd47769baf77fabfeffaffffb5680060747a03eb583a8746eafab4eb8ead7d7eb5febfffffffeffffffffaadb768ffffffffb6bead1b7b7bd777bef7d5a37db6b5b36,
0xf007df5758c7b57affb51bebeaed075b475bdbdebbbddef7d5a37db6b5b2a,
0x6e00003eaf5bfeafd001f6bd75ddb5d6c1c6db5d5bb5baffff576d0001d5daeb8d76edf7fa803bd7476beaebb4fd5debaeed7d5d775ebfffeffffab41d75a0dd5ddbdebbbddef7d5a37db6b5b2e,
0x1e0000eebada31f57f7f57aebfb6b6eaf5d47d75f5fbffebffed5b6ed1debead1b7b7bd777bef7d5a37db6b5b2d,
0xdc001defbeaea00ebbdebbfebfeb5a000fab460dd7d6b5dfffeffffabfed6bf57f6803aedaf5df7ea0368df6bafb6bad7e8ff7fd7575d7fd5db401fad6ef7d5ef5ed41d6e8dd5ddbdebbbddef7d5ff6a037db6bef56ed2f,
0x3c01f5db7df68ebabadf7d5dbafab0758debfeffbab6dda3ed6d1b7b7bd777bef7d5a37db6b5b2b,
0x1b80fb5d6dfaeadbaf6bb68eb68ddabbb7b7aeef77bdf568ed7db6b5b28,
0x1fdfddafb5800fb5d6efad1faeaed75daffa83afab76d001ff6b75b41f56800375aeb5f7df57df7db6f7d5dafeb5dbbb6ffb5f575c76ddeb7fd6fadbdebfbfbbfb6ffb7d8ebfd5bbeef7d5a3dabbb476bb5d777edbab5b2c,
0xf01f6badbf5d5b6ed1d6d1b7b7bd777bef7d5a37db6b5b28,
0xf01f6badbf5d5b6ed1d6d1b7b7bd777bef7d5a37db6b5b28,
0x76b803df7daebeadfaffbff6adb75dda3ada31c7103aed6d77fab5dbb76b7adf7f5fdbbddbdefab476d7db6b5b28,
0x204eba275d13d1d1f5b775fabdffdffdffdadfff7ffdfdadbd7b47bd600fb5d6dfaeadd63b401f75efa8eed1d75b7bdea3affb756d1b4eed1d77ab6eea75dadbf7bd077fd5b5d6d6b75d6dd75d7af7aeeb6f5eddfdffbdefbfd83f5bef7fdeffb7fdead07b404feb6ed6fbedbab5b28]
def ordinary20 : List Nat := [0x76b803fea03dfab6ef56b756c07da375daeb76b6efd68fd7575eb5dafabaf7d6800ebaeebbb5ff7fffdaeff77fffb6fb575d68fabfebd5ddbefb7aeef77bdf568ed7db6b5b31,
0x1ffff7fffd75ddbffefeb776fafbaf5d6f5800fb5d631bebd6d7aea37d7fd5d776fa8edb4000758ea275e83a38e3addbdef5075b475dab809d7a38eb77abdf6f7a03f5db41fbf6bebeb5b68eaf5df7daef77beaeedebbefbeaddfdfedeffb1dd6eaddfbeffb7fdead07747d776b1ebbb6ed8e8df5ddbeafabeedbab5b30,
0x43dfbd5fdeadebab8000000003eb777d406802007567aef5475ef51d746fad6a9d76b01ebed5bed6b756dea0ebab60eada775ff7fd7fdff5d5bb58ffaffad7d54daed680dbef5ff6adf6b5bab6f7f7bf7fb7d4000075d006e8fabafff7ffd5ed76f7d5fff7ffd756ed01d6d4f400136bd7d47d70037a31bf8c7d7ffffebfffffeffffffaadd6ed1ffff6eed7d5a36f6f7aeef0000759ebfeffabbfedb7b77ba803e7fbfffebfffed75dd46009cefeffffaffffb5d7b76a375f5af6b6b7fb400746e775fadaeed580d9bd7fd5635b7aef5ed7f7fef6fbdbef7d5a313d6d1bafb6027adf5b5d5b30,
0xf01daff7fd5dbdf5756e83a9ebfffeffffaadb768ed6d1b7b7bd777bef7d5a37db6b5b2d,
0xf01f6badb6fad7ebabaeb5dafabb401f7baffb5ed5d6d1f56bdbdebbbddef7d5a37db6b5b28,
0xf7b5f6b0000701befa38df7af5ef77d51fd5e83ebed75bdfda03feffabb7beaead0cf5ffff7fffd56d8ebb4076b68dbefdb757bb7fda377db7dedd75ef5ef776ffb7d8f7ddefaba80eadaf6baff6dd5f56ed2a,
0x3c060eb7ad6bd7fdff5fdbbbbfd404f1fedfeffaeffbfeffb6fbf6aead09fe8813d1febfeabfffeffffaadb768ed6d1b7b7bd777bef7d5a37db6b5b2f,
0x1f7daed77401b75bea36edfb5ff7fed6803adf5faaf68fd5ed1d775b5eebebeb5eb71d6ed3bb7ed1feffdffbff6bfeabeaed007dff5741d7ad7ddf576b5bfafad7feeadb7df5a3ada37fd7abbb7aeb8ef6bfed6fa8eae8faebd7af6ba0f401036a87bbef57d5b7078e7bf7addbeffa8003a1bb1c73bb7fd47dff7f47fdebb5ed7fd51eadbb7aeb8ef6bfed6faf7dbdf7edebfb5edefdf6f5ddeebdadd7b6fbdef7dfead01dafaefb6fab5b33,
0x6e03ed75b75d6d7aeadbaf6bb68eb68ddabbb7b7aeef77bdf568ed7db6b5b2e,
0x37001f7d75775fea0037bebd75dbd47df576b75006efafad7fdab75ff576d0006fb57df6bd7ad0075a3ad75bbfd7fdaebb5d46eaeedef5ddeef7bead1d7db6b5b2a,
0x7bdafb580003bebddeafbfaa3a3afbfeaf400075a3affabbdfda00efa83efabadbd5ebab6ffa8f6800ffaafb57ad1d6d1babfeffdfad7bb7fdaebaebfeb7fdfeb6f7af7bb7fdbec7beef7d5ff6a00f7ed5ed75fedbabef56ed29,
0x780ebed75d6f57aebdf5d5b6ed1d6d1b7b7bd777bef7d5a37db6b5b29,
0xf01f6badd7ebabaeb7683add1b7b7bd777bef7d5a37db6b5b28,
0x768fdfa834eeeb7abefeb5c0121daea1dadfd5b77ff7f7ffdb401db476eda3bdf57df51d1baebedadd7dad7a3bdf5db8dbbb77faeadb75dda3feddd7d5a31defbf7dbfab1c43bdf56d7fd5aeddbadeb7dfd7f6ef00493689b5bef6803aedfd7f5fd5fff7ffedbeddbdefab476d76d6fbeaf5b7b506dbed75b5f6c1bd75b5d5b30,
0xffedefbbffedefbbeaed77400075ff75effabeafafeba83d77aefaeed7740000680fab46377f5da3afea6ebaf5efebabfea0000d01d18ddfd1d7f5efeb5ff57dbda0e83a9ebab5c7b776fbd7501ed63aff47fd075d5a80eded7d5d476bba00ec7df5d76baeb5dbfa3dfd1d1f5dd6bfea03b76baeb5dfd1efebaeb5ff51f57afdbf6f68fbe80ebb5ae03db5db6eeddefdfbd7fdabef576838f7d76fb575e83efabac77d75faffb51dd7df57d41feffabbaf7d5d777d6803fed58eb747fd4776fdfbf6ffaeeaeedd6d63ba0efebfea3bfaffab76d80f57e8ff5da3bb75baed7fbfeea37fad7eaff47fdff5dd5f6edafb5d7d01a3776bdf5f5efab1dd077f5ff51dfd7fd5bb6c06babf477ebb4776eb75daff7fdd7df63bbebbb7df6fb826e8f7d75f7bef6fbbfef7defbdbd7f6bdebbbdefb6f6f5ddeef6beaeebb5ded7b6df7bdeef7fab407680f1f46fa8ebebdf75f6fb6fab5b31,
0x1e03efabadbdd6375d6bfed5b6ed1d6d1b7b7bd777bef7d5a37db6b5b2e,
0x7f6d70076fbefabafab71b75affbff6ad83b6df5a3b5d68003b7fd6baebafaf6ebda00dadbd4751d6b75d5d7fdab777ddb76ea3ada30137afeab121d5b41da3b6f636f603af6a07beadbf56f6ffabfffedabb763aeb7b7b5ea6ddaeb7d7d6b5ebdbb6bededfd7f6ef76f7bead1db5dedbab5b34,
0x3c1d1b80980e8e8ddebfb407daeb6fd756dbb475b46dedef5ddefbdf57501bedb5f56ed28,
0x780fbeaed6df5d6bfed5b6ed1d6d1b7b7bd777bef7d5a37db6b5b28,
0x307e80deafab7afd7ebdffdffdffdbeafffbffefedf56f5d5c0001f6eddf501d1eac7dfd5af074003f6b5befb5dadec76bba37bf7bf7fa803aeac001db5adf7daedf7baebe027b7fdffb5f680c4ddebfed75d7a8f574744f6bd1e03f57b7fed7d75f013dbfeffdafb40751ffad6ef5ff6baebdfdeddf7bfb7f7a80fbeaed6c63aebad756dd7b5db475b46ed5ddbdbd777809d138d38dfb538dfb5d67b7deadfbda0f7a0e3aeb6dafabbbaf5debd7b5fdfeff7b7deddef7d5a3b4075603a0f5443aebab63ac4def6f7a8ed7dad7db018eebbdeadf5b5d5b2a,
0xf007d5d75f77d5f6d7d58ea3b51ba375d5f7fdd5b6ed1d6d1b7b7bd777bef7d5a37db6b5b2d,
0x1e00fb5dd76bad8e37aeadb768ebad1b7b7bd777bef7d5a37db6b5b29,
0xf001d7df576bac06375d6baf7d75603df51d75d75daebbafabb41d6d1db7daf6babdbdebbbddef7d5a37db6b5b2a,
0x1f6bed603dea0f40001db680ed63d6d6d6c126d1d13d00000001dfd475aeb5fad1d5d75adb7aef57ef7f680fb7beafb756dea037d01bebed5ff7fd56d8f680eb68dbaf76ffb5f7df6ef7df7dfbefafafffbffeabaeedef5ef76ffb7d8f7ddefaba80fb5ff6dd5f56ed2f,
0x1eb77401f7fad00075df6dea3b5daed76bbd401debeef6bbdbababe89d126d757bf7eff7faffffaad8000eddeb7fd56deaef7d5ad6fa83bfdff57db5d5b3636eaffffbfffeab6ffabb401defbedeefbedf51bd75b76edafb57ad1d6d1babbb77d6d006d1b5dad7d7a3eadb6eddf5b7bfb6f6f7debbbdef6fbdef7dfead018dfb6fab5b33,
0x1ffdffd6eefffb6f7d7af40776f5deef7d5aef5800ebfeffdadff6b6800ffbfeab41dbeaf7ed741db5d7adad06d07ed75d6d6bd4001d63bd50eb6fb4001d7d076beaebb7afb5b5f6fb5e80003b7d5b6edf51d1ddea003ac1bdef577a0eb707d5bf68020741dadb5ddeee0fab7ed7b4779edf7efdebfedff6fc1eedbebbbf7fd5f7eff6ffbfefbd6800dff55befbeaed7d58e301baeb5ff7fdff6adb1da0e8eac71db5dfea3ada369d1db5f57bbde83aed60ed8f7dd7df6bdebbf6bdfdef7fd808007def501deac137b46f6b524d37b44d37b5afabeeda0ed1fdea3adfbd475aebdbadd7aefeff6f006f5e83b83b5dadf7abd681eec77076bb5bef5fb7dbc776f7df7dbd7f7bfb6f6ff63b6b7f7dff6ffbd5a0f40758c7bd56fa8fad06eebb1b7bb5beec077ed7df6b60ebb6b77adf7aeaeadd2f,
0x3fb6b800ebed75d60ebaf5bdf5d5bd7afabb5dda0ebfedada3db41faf57d5f7ed6b1ebc7c07683beafbf7ef57576edbdf56f5d7adeb77bfafeddeedef7d5a3b6bedbab5b2a,
0xf01f7d5dad8fa83776b6f575d6bfed5b6ed1d6d1b7b7bd777bef7d5a37db6b5b30,
0x78ef5707ea37bdeafadebfb407daeb6fd756dbb475b46dedef5ddefbdf57501bedb5f56ed29,
0x7803ebadf7da9ebefabb75f577d683f5ff7fdd5daed7d5da03aebd7bfeffb56bed6d1f56bdbdebbbddef7d5a37db6b5b28,
0x780fbeaed6df5d6bfed5b6ed1d6d1b7b7bd777bef7d5a37db6b5b28,
0xf01fdfd5d6dd75ebffed5badda3aed6d1b7b7bd777bef7d5a37db6b5b2b,
0x1ef6bed600027b5bafa8f06ffabbd01d776bafdefed01f7d5f6d6dfb56d6c6dd5ff6adb7fdbab6dda03ada36fbdb5eedff6ba3d7db7dedbaf7af7bb7fdbedf56fad6db5b756defbbdf575006daf6baff6dd5f56ed2f,
0x1e03bdf576b6003c7d5fdd637d7d6bfed5b6ed1d6d1b7b7bd777bef7d5a37db6b5b32,
0x3bb7af5deb0007fdff577bead80c06e8ebad7fffdffff55baf5f51da0000fadfa37efbeaf6bfab001bad3775d5eb5dac18e8df5adf01ff7fdffbfed58ebc7c07d47d5b7d4018e8dd7bf7efdfbf7ef5076b68ed7540ffbfeffdff6ac75e3e03ea3eaefabefdfbd5efbd000001f5d0006fa8fad1f56fbaf7d5f5136bab6bafaf5badebef575ebdebbd7bfbdeffb1ddfbeffb7fdead076b7adebd57a3afb6b7ddbab5b30,
0x3c0007d58dd5dadfeffabbdf575188676d75ffff7fffd51bebeaed075b475bdbdebbbddef7d5a37db6b5b32,
0xf01f568fab5e03a3a375f7afed401d1befabaed75afd1ebfdff5ff6aebadda0eb746dedef5ddefbdf57501bedb5f56ed31,
0xf01dbd5d1ba83bbafaf5746eaf00075d01d75d58dd7abd7ffeaef5fda8003ed1dabb5d75bb7f5a0fabeaf5d5d7ad776bfeaeda03ff5ff6aedd5d75afb47d5af6f7aeef77bdf57501bedb5f56ed2a,
0xf01f7d5dadd71beb7ad7fdabaeb7683add1b7b7bd777bef7d5a37db6b5b2b,
0x780fb5d6debd756dbb475ff6d6d1b7b7bd777bef7d5a37db6b5b2a]
def ordinary21 : List Nat := [0x7bdafb5800eb6bebb5f5a3a0fb5d6eb8debabaeb077add6d6ebafad6ebedebefad0075ba37fd7abbdadd754f6bdeb6f6f6c04f7fd7bf7ef6d7d77d6dff683fedd741bd775badbb7afaff6ffb60f75b63bebdbd8f7dfdedbef5f7dbd7bddedbfedf60d8dbab75d77ddefab41d1edaebb5def5fedbab5b2f,
0x3b5c001eba3a3b5fabfad7fa80fb4000751effabff5aeb63ead8eaf5d5b6fb68ebad1bfebd5ddbefb7aeef77bdf568ed7db6b5b2f,
0xf7af5deb007fdff577beadb0753aebfffeffffaadb1da0ef3daffa8eb68db9ed6f7de8eb1ed6debdebbd7bef7fd8efefbfedff7ab47d1eb7ddbab5b2d,
0x3c07fdff576f7d5d5a186ebfffeffffaadb768ed6d1b7b7bd777bef7d5a37db6b5b28,
0xf07abdabc4d37b5f5f7afed407df576b6f47d5afafad7fdab6dda3ada36f6f7aeef7defaba831bedb5f56ed2c,
0xfb5d603feffabadbafab5ebfffeffffaadb76eb5ed01d6d1b75eedff683a37d1d1bebed7dbd757eadd776f7af7bb7fdbedbdf77bead1f6bfedbab5b2c,
0x7803ebadf7df576beadfd7d6bfeffbfed5b6ed1d6d1b7b7bd777bef7d5a37db6b5b28,
0x43db5c00001d001da3a3abab7fed6baa7b58eaedbe88000007ac013fabd18eb53eb07ac1f1f7c7a789a7befbed6376f7ea3e3dadf57400004c109f58df5078f5b7d5b6d7f7fb6803b46ffbfeaef7d5dad0ceba3afaf7fd7fffdffff55b6ed1d6d1b7b7bd77780fbd5d01ee80deb6fabef56f6ffefea0031d7fdab6ffabf5fdfd6dddef5eb7dbbef7d5a36d75f6c77b1edb5d5b33,
0xf007fdff577bead18861baffffbfffea8df5f57683b5b475bdbdebbbddef7d5a37db6b5b2a]
def ordinaryCells := ordinary0 ++ ordinary1 ++ ordinary2 ++ ordinary3 ++ ordinary4 ++ ordinary5 ++ ordinary6 ++ ordinary7 ++ ordinary8 ++ ordinary9 ++ ordinary10 ++ ordinary11 ++ ordinary12 ++ ordinary13 ++ ordinary14 ++ ordinary15 ++ ordinary16 ++ ordinary17 ++ ordinary18 ++ ordinary19 ++ ordinary20 ++ ordinary21
def sixHoles0 : List Nat := [0xf00000068000026d5fff56c7831bf1fff6d07adadbfd5f7d5daed60f68eb5d75a3dbb7effaaebadf5ff6add7afabb406f5d6fa8fb6babdbdebbbddef7d5a37db6b5b37,
0x1e000000000f6ddef576dbdda80eb5d75f5beaef558fbea3aeed0741b6befabafb6ba80375b1bebeb413adf46fb1beddb76eef7affb5751d7fd5db4180ed1daeffaffbfed75daea0dbdbdebbbddef7d5a37db6b5b36,
0x3ffb6dfff6db5bbdef68000000000ffa80ffa8ffa8ea00ed1b6bb58ebaffff513d7afd7fa0eb7af5ff7fffd75b5d7faffbfffebfedd7fdbbb7d7febfedff6ebfeffb7bdef7bdebbdef7bf7eebef7fd583bbeaebaeed7d0075bad80c19bfff5075da3aed753bd7d6037a0e3bd7d43b758eeb75e3eb3deffabfeffbfeffbeaea0003bfa8eb5f5f5adefb7a8eeebeb76beafb6ef6eea0ddbabb7683b406eb6da0f5ff6b76befab7475dadf5b75deedef7bdbdefbefaffb580ed6ee80fb56b68f76beadbeafa8dbafafb76edef7b7dd758fb75747b5d13d63a376bdf7d5f7fababb513fffeff5ad76800000000003ed46eed076baeedb7ea00fb576baebedaf5f6d7d407a83ed5c00000007df54063d01bfe3fdffff7dff7fdffff5404e7fbfffffffeaea00dfc7bfeafabdf57fd476b37bfeaead7dbb680e8f7fd5ad7df5007aed768eafbeaed7db5ff7fffd5001df56bfeae83a31baebaeb475bd7bfebfed5f7fd575bb40076d68eaf6b5e8ebaeb5daff5ff6b7fb75d7fdbfdbdef5ef775f6a36f60ed76b63776bebeb7dd7dadd41d41f68ebabafabeaebdf5001debd775d4007477d5ed7d5bd6debfd7fd7fd6fbafb5ba83ea03d6f6bd6f6b5d7d5f575efabdbbdf5d077abeadf6f5b6ffbfeebaeeede8fad60fbd6b741dd7577abeaebd7f68f6b13ff7ab6bf57b1dc07adafabb683bb6275aef5defdafadfdfd7f6eac487deadaeff51a03d6db63fed6bae8ffb47aeaef51d636fbbdafaaef5aeb75ea43ef56d7d5aeb6f5edfdfef7bd777ba3af60ec75126d4f7bdff7bef1d77ab6ef5defb7dbdff7bfefd5a0377b5b60376d4ebbefb7db0075a03e80e8f75b5fef7ab5b39,
0xf0001f501defa80eeb7d58da0ef56eb7bddfea03b77deadd75b68efabdbeaeefd07affbfeaeaeefaffb7db5077a3ad75efbea0faf5f7d5f6ddb5f575076bd6d83ed6f46f5f55ff7fdff6ad75bb4006eb7dbad6f463eadebf6eb5bd7d400701c1df57d7fa0eebadda3eaddafa3baddafafadff7fda3a36bf56dafd7fbfffebfffed7df57fffdb7f7f5d7da8dbdbdebbbdf7bead06fb6d6bb5ded37,
0x76b8003df7daebeac1dd75affbfeffb56ebd7d5ed7b68009e3adfd7fd6dbadf51f7b68f5f5803abe3b76df7dad8ebd7d5d5dbb4f5befd777bb7bdf5683ea3b6bbdb6b5bb6ebd38,
0xf001eb7da0f6f6fa8ed7df5a000eb1d5bab6fafbfdf54000075daead01bebfdf6badb7fbebfed683bb637abea3aeb6dedbd7da3adf56eef77ffbabb5fa0f47475dbfd7507fa3ab5d6b7b5f57d776efdd5f7beefaeafabb40007d5f6eaebd7a3ad75daeb5eb7809effaffbfed5ff6eebea031bbfed75edba8d6f6f7aeef77bdf5683ea37db6b5887be8ed6bb7475adfab7a0edefefefbfbefefeebffffeaf6bfb6b75f7fb7db5d8e3bb6c1dd04edd7fdbbbead1f6b6e8e8e37ad6efddbea3bfdff5b5ad80037afa3eba36d6fae8eba3b5c01da3beba03feaebadf7d1d7adb7afafb5013ad6b7d75c01da3a0d6fafad1da03eb7aeeedf5fffdfffd51db5ebfdff5b5aeba7d75f7d7befb6b7bdaf6faebaf7df683f68f5efb77fbdff680fad7fd6ddf5fed683d5b7b6dd631baeeddadbab6eb6df57abaef57d580000000c1f5a3ebebadfd5fff6ad68c6d1f50001dafa83b5f51d7dba8ffaf68e89ebfea3aeafdff5ffb7bd7fd6fbdfdc7fd6bac7d7d6bebf6f5bfedddf6fbbdbbbeedf77dffea003a3768ddaebead7d4747d5f5a00fad7476bd7d6bd63eafad7b777d6baedddb7d5defdfd580fad75f51f51f5bbebedc75dbbadb7d5b7d8fb6b75bf7ec751bbbdaf7af7ef7fbfeffbfdffffbc7d6bfeb6e36badb6fab7fbfdff57aebf6d3b,
0x780d83ab7df6fdf6fabefa8ed1b75ddbefbeb58c60ddf47adbd7da800e8eddb46c76eda3b7bea000c6d1d6ddc6dddf501db41d1d75efebda8ebaed5defbedf41bdf7dbe8ed76bed1daed7dbb776eebfed5baebdaeda0ebaf5effbfedff7bafef568dd5ddbdebbbddef7d5a37db6b5b3c,
0x1b803a0eeefd7fd5f77d5dadbef5deb5f7fdd5b7fd5da00038f518f777d0075ebec07a36fbedaed76837dabd80ebbd5ed76bb5df751bbbee8807b6b6eefba03dadb7daebb68375d6f7d75bdf5d100389bbd5ff5df7f5ff54006e8f400076bfeaffaed680389bea3bfbbefbfefffa80003add5b7404ed6dbb6fabfebfffeab5b6a1effbefdebfea8000eeed7fd5ff5ad6daebe8eeef5ddbefbed5ff57bea3fffeb75d68dd5ddbdebbbddef7d5a37db6b5b3b,
0x1dae03eb1d75ba03bd7df6a13ad75ed1d75f5bdbebabed75bdf5d5bafeab18e3aeada75dfbdbdef5ffff501baf77eb751d77ef7add7bd6d6fef68000ffa8edadf575d776bebbebebaf5689cff5d4060fb5d6ded5ebab6ffabebdf5a00f76bbdaf7aeae8eb68dff7fffaf5776fbedebbbddef7d5ff6a3ae8ed7db6bef56ed39,
0x1dae0dfb4004fa3ebad0706363efdf7db8ff5ff7d7deffefeafad01bdad76e8f5f6ddb580f1efbf6838ddda377df7dfbea3dd5d5deafdbedbb6f7f6fef7400000001dfbefbfea80301daed75d47aebdf5fea0003afa8fabaeda0ed75b7f6b5fabd06ee803d01ebaeadd1b6ebd603ebae800f5d75ebea36fa8dfd7fd7abafd7476037d5f6fb5ebefaed75e8000ebfed41df75d6fbd5fafabeaeb76f6d1002780e8ebadffa9feffbfeffb5ff6fddfabeb76f51beff7fd775776fbbdbd777bbdefaba8036ffabb5edf5636c76bedb5f56ed3c,
0x1ef5ebbd63e800003d1f5d75d7dadbb5d7775776fbdd1f51fa0dd758d8c7d1f5dff7fdff5f6ea3eaebd7d5dfeb7bebabb47dfbf7af401eb7af404f7fdff6ffbfefbfef7f77beaffbdf75ff57d476b7ef5ebdf7a0eb7576edfaffffaefaffb5d5d6e83aeba36b771d75d776fbbd75ddf75ff57d7fdbedbeaebefbebd7bd77af7deffb000077a3bd740775f7fefffab71f47d7475dadff5078ebadbbfd5f5db76d777efbbfef568ec7fd6bd6d6f5ff5bdf56fd6fbb756beaed39,
0x7dafa3f47df7da3d75debbd7da8fd5ef5fbf5401fa3f40747d6baebd401bab1dbdf7dac6db76dadbfd7eaf5faa003b77f7f75b7bfea3d47dff51835fbf7efd54ef6fef7abb7d6fadafefeafb4075dadff568f5d07a8eef57fada0dad75ba0375d1d75bdd6ddb5bdf75edd776ffaed7bfebeffdd47bddaebdf1ec776ffafbff757befff7ffeabdab75ed5dda00ef41b627b5f77bfea0e8eeb6ef5debe8c75bd6ff57af5583da37b5dafaf68ded76be0e37b44d37b5eea4d37b5eebefe0f68ded76a6f6bb5f7f7ffdfd7ffdfffb476bfeb460f5d60defed1ddeaebd7bdededbfed407fdbd46fbd6d1ffff6f51befdad80fa8ef5f6f5077d5febbfdff68d1efdfbf6b1efdfbf6b6e0000fbefab0068dda0fbeadbd51bef5bef5b7edf4001da0f5f7fd77d463afaf5ff7fd5f6bfedad36b43bb76dbdafabd7fffdffff5ffff6adb7aded00757eafb6beed747febfed5f5631d6d1b7dd80ffaf7aeb10e8ed6b63b683c76bb6fbfa8c76edbdb7dfdfff7f7ffdfdfff6fffbd7f7bee9f56ded7bdebdeedff6e3ebefdfb7defdef7deff5750075b741d7fb4758fb5d636dddaffb7fdb7d5f56ed36,
0x38df5d0746e80306f5efebfeffaa03eb507f6beafdfaaf7deaed7af5deb000013bad6dbaebabbb41f683d68ed75bbfd7fdfff5401d75fead7aeaef5f7f55dad1da0009e3aebd7bfea00306363bd5baff5ff6baf7bb5daea369eef7a3eafadf7adaf7aeeeb6bdfdef7fd8ff7dff6ffbd5a0f5fbbebab5b37,
0x780000003b5f56366eefea3b6eb47dba83ea35d1dbabbb071bebed7b5d7d40776c75aeeda3aef5d6d6edefbed37b7df6ed7b7d06dd6fbf6ef7d7dea00edaea3b63b6ddba3777bdf7d41baf5d77baffbd475000001c6da038da6ff75b41f57b7d41baf5dfffeffffbfed46031bebedf6ebbdd7bfea3f7af5ebef576d0076b1b5d7afb5fe36ef7fd7fffdffff7fdafb5fdb5d41f6df5b5d5ddbdebbbddef7d5a37db6b5b39,
0xffffbfffebfeffad00000006bb41ed6fabbfd5aeac0075df56b5baef5000077fab5c07d5aeebeac757d5ebea82757d5eb41ed1edd7b41d7b5d583756ead80fabacfabaf7fd5bbfeadeebf7eaeb000007d500075d18337f507d51d0075d18337f507adac761eb6b6efa00031898f740018c4c7baeb75ffdfff568375baffefffab71bbb5ffff7fffd57fffd506ebfb5fff6b7d7df6bd75bd600fbeaed6ed7a3aed76b5ff6aed75a3b407af54746fbffeadf75d5ef5ddbeadad7bd757475adbada3ead0f5eabed6fbafab6bdebabaf7dbde83feabac1ddadefbd7beaf7aefbefabd77f7fb7bfec1b77efbfedff7ab41e80d60ebaed75dafabeedbab5b38,
0x1fdb4000001e803ae80ebbbeaeb5b6bedbbeefbf7f577abd7dff5001f5dbbabebeb5f6ddf7effabaefa803bd751bea3ebfd5f5f5fafdfaa7df76f56ffeffefffbd5fff7ffdff7abebfab80eaef7ba06c7b7df6beff501d07afbbeaf7ddadde80e80dbbaef7abbeb683bb60fab8eefbed75d5def740d8f6fbed7dfea03a0f5f77d5efbb5bbbbefeffffaddffdfd7ffda80fbeaed6ed7ddaffb576bad018fdadf5fabeb5ddb5f5afadda0e8003b5b5836effd5df5b46800000eaf7a835e8ddedbb6d7add6803d1ffffff56edf5aebaedf57fad75d0637768fabfedaddaeedf7daeadd1ba00faeb5eb8fbb5ed3eebdbf7bf6f7bd5aedd836ebb75f57ebef7abbdfd7f6ef075e3addeb6f7b57bf6d00180ddf57ab0076bf575b777abd075b6d7afeafffbfff6ddeddbdefab476d0776fb5d5dafb6375d6ed6eaeadd39,
0x7f6d707dad76bbbf7ddff7ba00fbea0ed77b5baf5dafb5deaed6fbfba8c001ebba0ebfa3d6f80dff5df7dbbdf5dfeffbbb5758eaebad757d5d6ebbb41ef575bea307eae8fac7d6edad77fab5dbb7d6d63ed6dd5befebfb77bb7bdf5683b5ded7476d7db756beaed3a,
0x9ef5ae003ac007d71d5fafd41d6bd77bf5bd5afd7efbfeb5f57ab680031bb5f7dd580dff1faf7fd5b6ebaed013d75b76f7b5d440f56d1d77b5af57f7fb680ffbfeaef7d5beffbaa1e8ed75affffbfffeabeaeb76800000000c000701c6e0003013b003b5a7f800000008001027babfffffffd5ffff7fffdbd5d6ef51b7b7bd777803feaffffadb5d6fb5beb7b57aded5bed1ed6f5eb7dbbef7d5a31f7df51dbd5beb741daf5d75bb1db76dafabfadd77b476bbd5d7db1edb5d5b3a,
0x1daebebbd75d769eefa8df507df51ebbaeb6ef7bbeb7bbbfa80000ddaef401d7bfd406dd1f575dded7ddf47bebefbfebefafb7dbd4001d6ef7affad75f6dfddf7da0030746ea003e8eb7b1bbb5ff5757f50001b7a037d5d0007d5f57fd5ae8ebaebdbb7dde803c18d8eef7a3fd7ddfeffaa0000c75d7ebe036bd53aeeb7fbfebfebfebff6beb7f51bf4001d71febfeffabaffabfeb76fa809e3fd5ff7fd75ff6dbeaffea03ed5d7fffd401d1e9fea03ea3c075f5effaffb5ff7fd75dabd400018000c6d7f5ff7fdff6fabfeb77404f7fd7fdaebeefa8031dd6d7fd6bfaf7efefd57ab77401d000075f56fad1f5b5f57775f6dafeafa8003d6beaf407bb5af7dd7affabefbeae83a9eb7d7d6faeadbefbeafffad6c001f5d6fbefaa7afbeaeddafab019fe8ff5ff55ff7fdff6adff5b5b7fd5db41ff7fd75fdaeb40777d7daeaea0dd76eddefbeea36f6ee800eba3b7ad01d1daeff563afabdddefedbbdf7aeef7bdbef7bdf7fab40188777bd5d75bf6df56bb5ded3b,
0x6e00ffadbea00ddf5fd5d746f6b7ed777eeffff51befd7df6fabfffed5a1dd6d831b757fffffffdffffffff55b7fd5da000dfdea03eadd6bb5b6ebae8ef5edd40dbb76d7f503b7d1dadaef50018dbbd46d74775d6b007fd6d1da0027d5ebedddf575f6addbbbbdff5df77c775d6b01da3b407d5dbbabafb5776efafbfeefb576ba0f5dd5dbd5b5bbabbdb77bdb7aeff7fd5ff6eaf6d476b68dd5ddbdebbbddef7d5a0df6dad76bed3b,
0xf000063ad76b6bfdff5007fd6beaebaec7576e80c60876f575afb46db5dbbe80c01d58eadf6b1eb7d5b7beb77adbdf500d4757fb5aebaec6bb75ddbdf76bb6f7d7b7d5d58307476c75bf40063d1db7d5b7ebfeabfffeffffaadd6ffabb41daed6bfed68dbdbdebbbddef7d5a37db6b5b38,
0xf7af5deb007df576b63bd6eb6ddda0ea3ad6d7affb56df68eda0d3ba7bf6fbfd7fda8fada376ae3dfb7d757bef475addd76fb6dd7af7aef5efbdff63bbf7dff6ffbd5a0eb18ded7a3f6b7ddbab5b38,
0x1ea00dd7d751f01bfaed75ac7a37d6bdfdf680e8fabe03b76df57d6febaeb1eb5ebed6ebdfdf680c77d751d1f5af6bb7dfd50060eb7bddfd58ea71a06bbabd6b7b5bd000001d75ee83ad76bb6ead8d7dfb75efafbd01d5d41eb6bdf51d7b75bafafdbadd7d7da8ead8c7adf57dbb68eebfea003ef5f5a3d1d75d6000dd68ffab7507d5b6bec7b6bef5f5f5aeb7ff506ebd01d76d6fbedf7a3abbb7d7dabb5bffaffb6d7aeb5f7ff5b5f7ff5f57ddebfbf7f6bfbfafffbffbffed757abb4007aead600f603b5beafd5ed6eaf5f5aeefa83effa803d53d7fd5fd407777d401d1dadbac75fd7575df6faf57f7efeff7ab6e800fb47df5ba8dbeb5a38fab7d7575c076bb5b5fd407da37beb751f56ffaead1c01d1dd01d1dd75d6bef5d5d701f7beaed6d7f57d7df7f7f7d7beb60fb401f6badf51faeafab6d75dfeafbd7beb4075bbfaf7fd7abeb7d5d07d5b75757daba37ffd7abbb7dd7d7befbeef7f6ddefdf6f5ddef7b7def7beff5680ed7d6fb5ddadfb6fab5b3f,
0x1b800000faf51f563ad6f7effabb758027460ff7fd47fd1effb1ff55dfb6b07df57dadbfafad7fdab6ebfeafaf7d6800faeb6beb7d7fdbabdb5d1d6d1beaeedf77aeef77bdf568ed7db6b5b38,
0x3debd7d60000000e800ec631ff501bbdf5ef6eeb58fbeaeb63fead7dbd5b6bab7d76f7d503c7ad6d8eaeebb7d7b4060eedafabedd407768eaebb5bd7fd5f57abfffeabb5ddaeda3feffffad1d75b475d5ddaf7dea07e8ebb5ddbdbef51d76800f4775d7df5777ddf5f6edad6d8ebadf7dafbed76edebdebbd7bef7fda7d5b1ebd6dbff55bbaeefdf77fdead1f7fd5e8ddaebd75eb7ddbab5b39,
0xed701f7d5dadf57f5f5affb57d5d7da00eafb5f7df76edf7f57df6d768f7dd7da3eac060ed6eb77bbdf5eaed7476ddeafb6baebbddf5d5d7beafbeb7b76d001beae8ebb637d475aed8ebb6eadfefb5fefb5feffafafbeaeb7d460deb6eba3afb5eb75d7b5ebddafb6ddedb7dafeaffaf7475b6dac1da0ebaf5ef6beb6ebfb5d7da3db6bbdaeaf57d7bac01d77d477d1df406b6fa3d6d6faea0fafabd5bb7b476383a3ed68dddb5f6d60efb5ddafabb5d4fb75edb5daebade9d7daeed6dbdfb401debee83b76edaf7d6d7f5fd6fbac7df7d6eeb7b503fed7fdac077a8dd75d75bbfb683c1bd47d5dbdb407dabd60ed6df7ffd407d1d6bd6b6ffdb4775d7d7fdabbed7c76efb75dd800efe803ebffeadd7a8ead6faea0ded776d6dd7d7fdaeeddf6bbb6fbefbf57daded7df6bc6ed7b7df7d5d5debed75ed6b8dc71ded63adbedf6daf6eebed76bdbebafb5d6ea7f6add0ddfa77df5b6fdb7bdbdfb5dffbfdffff576afb6ec7daee8ddefaeed775bb6c771bbf7eaeaeeb777d747d6bb5f6bed1deadb06ee8ed78eed6c7baeb7df7e8377476bc776b63dd6df7dfaffbfeafbfdff5ddab741f7faf7d5f5b6d7dafbf6bafbdefbefafeddeedbdefab476d7db6b5b3f,
0xf6f5f58eff6f7d001d01d1d13a27aeffff7fffd5e80d746bd7471e8e3bb4777bf7fbfffea00dd06e8dd75dbfdff57fffdffff5d5ff7fdfff7aba0003a03a3a2074744e89ea07477fafefabaa069e8e89cfe7fffbfffffffebfffffffeffffffffaafbefef57580c075a3b5a276da27aea03aeb4763831c76ed006e8f5d5d75dd7bdeffffaffffd56ed00007dad8e3e3bb5b7af837dc7b7b7f7f7e3db7f7fdddeffefffbfffefd407d7d7ebff540075b5bd6dd7affff55dd838f5efbf77f51db60dbead83b6edbb6baed1ebadd7d5efa8f01dbf6bac7bbb0776ef7c1df56ddef8f7df60f1ef8f7df4f7df7ef007d0757d589d7d6f890fd5befdf6fbfffd5d40077dfd5d473b5f86bfd7fa0000e03b58eea04ee86eb7bd00000001db0001c018ee9d7fffffff5bfffffffc7fffffffbfffffffebfffffffeeb7fffffffbfffffffebfffffffeffffffffb5ffffffff7fffffffdbdef57fffffffdbbb5ffffffff7fffffffd776beaeddbea36ef7de83b5b6d7bd7bd77af7deffb7d5dfdf77d5a277af5ff7fd6b7fff5d75f57763ebfad75efbb756beaed3c,
0x1b80fabeafb47d7d5b76bffea036ef401f5badb7410faa1f57d5f6809b76f6ed0000100ef570706debd41ed75ef7ffeafffffffeebfa0ffefffabeba3ebd01b5debadd5d5803ed75b1e8dadb5d5bbfffeaeda003edd75d683ada027bfebfed76ac6eaeedef5ddeef7beaea0fed5ed1bedb5f56ed44,
0x27f7b5c076beffdaf407bb5d636d4dd7ad7b7b680ded075ddae803060def680df6837bdbefb5f7dddefbedf5ff7fddf7df75600000f5bd7a03fd1eddfaf5ebfea0037a3d7afaeed63dbadfaf5ebfebfebffafd01f47d7d75ff5ff5ffaf5edff5dfebff5ebfefffabedf6fbd5da021f5b01eefeae763dbd31e8dd6db7d5fadf5f47fffffd1ffffff5fd7fffffd575f47d7dadb5dbd8f4007af7d5b6f5ed683ac7d5d68f6bfeaffad7fd6bfeb5b6fadeebdff6bdf5ea3efefebefefebffead007ac78f6f57febfed07faffb5d59e9efda38fa8f76bea87fafadb5da074f47faffabb6bb7ed7fd41efba0ebb1ddbebab7eb75deed6ef507a0ffb7fab7ed5ed741f55bf6b7dadbdddf7aefdeb7ffdfed01e8ed13d7fdff501bd06f5d7daffb6b4e6e8ffff7fffd7fffdab75bb47fffdbd7fffdbbb5f568dbdbdebbbc7a8eedaffad134ded6f76ebdbd7fa0ffaf5dd7debfbfdbfb6ffb77defab4600ebd7bebfd47ad77ab01dafb7fdaf6a7bfbefb5ea03e8fafb41e3df6bdeaf449ff6b58ebdbdbdabedaeefabedbbfdb6b5b37,
0x4f6bfbfea3bd680fad6b7d5ed5ddadc07df56fbeadedaef60000000e800003eaebeadefabed6bed75d77bfeffb5f5ad1eac001bdf575afbfead7dff56bd7dafbdbbefb5f5adef57dff7fea80c07a3adbf7fd40603d5a3aeb5f50063dff577d5ff7abaf56d7dab800027ae3bbbd00018ff5ff6baed0018f5ff7fd53fd7fdb7fdff57bfedbdfaeff7fd5ff6ddabaeafaddbfebeaffff7fffd5f7d51fa800ebad6f5060000f47d7d6eaf7d7fbebfdff5007ebfef54007d7d7fdebfed600037fdebfeffabeafab6a75bb7fd757fffbfffeaea3f57abfbfdb5f6d07df55ba3d503da80003b5d01d5babb5f5bb7d407475ad7db7db68c7abf50768dd5d57d5b41d7dabd6ed7d6efbd401f7df7ef5ff546defbea3ea376edf5d5dd6ed7d580e8ebdfb7d7dab5daed6bfeffbfed5b6ed1f7d5b46dedef5ddeffaba00dfabd7f683c1d7bd7f6bdbdbef7d5a0eafb57fbfeadf6ad1ed18fb603ad757d5f6d3d,
0xfeda000ebd7d6faf7a8fd7df57d5faaf700007d6ea37d40001bbbabb4001dbbd5d6bea3e80eeac400eba3de8ddbbafabafaeb5f6ba275bdfa3b401dd7a8ef7ed5b5bb6be20751d5d6ed7c7eac75bdf57576bae8ed75bb5beafbdf5afb76f77d5f7df7b7fbeffabfefffffafffffebf77faa003a098feaeb77d407affabade80ddaeb76dddf6fd5ea03e8ebeab5defdff5400001deef7fd757d68dd58c3ab61b7f6bffeaef76b680003b41d46ef7d7bd6befa8003ad1dad01f6a03f6ad6d07b6dc6f76da75ac6daeec6ebbdf6bfffffead7d5bb76bea30001b6daf6db5bafabaefabaf577efad0ed5bfbdefafffabaf7adfefea003ed75b1d5ebab0636fadb7fd41f77affabba83adae8c001d63aedf57bd7574001831bdab7db7563ff7fffd5a33b1bbd59eed58775f56d6bb763feb5d7ff5ade8ebaeedefebfbfadbb8d37dfeaf6bae83beaf001f7fd5ff5eebefebffed7ffd5fbfafeddbfeadbdefab476d1dedbbed75756ed38,
0x3c07df576b7abebad7fdab5d6ed1f4000701d5b7575f56b75a3aeb776d180e0f76b7d5adb463d76a3fdffff56f51b7b7bd777bef7d5a37db6b5b3b,
0x7ff7ff7ff6beafffbffefed6ebd7a00fd7468fd4dfaec758ddeb0006ba8eeaf407f680df6ba03d7d5d7b5f47adf7dbef57fdac060ffad46dd5ed07a09b136ef5d5bea30103b5bab83a37d7dad6dd0075a0e8f7defb7efb7df77fffd5a36fbebaffadda0038e83f5d77abbf7feaedbd5daf401dadd07efd47efd5d400775b6eededfdf7ddfebfa80fabbdf7aeaf58000000e80003a0eb6bffedd5da3fed1b67bf63dfbf7bfef4f7efdeffbaffbfead7fbfd5d4076b741fbf51fbf575000007571efa3dfb7ffdfff7c75fdff77fdbffefc75fdff77fdbffefdff7bfd7ffd501f577bef5d5ffff5bfffeb63f5df7dfbfdfef5ffff51d7bb5e9d75befbdb7ef5ffff576eedebfbdfdb40001fbea0ea0eb68edbaf836d1dbaf8375bbbfa8e83bb6f50001df5007eb75d40075b41d06dbfabb76c75dbb76c0075b4636f576ed8ebb76ed831db6bfaeaebaef1bdf77d4000768fb5c0603d077abd737b5d63ed7bb7dfdeffffbfeffbfbfffefbfefeff7fffdff7fffdf57fdff6bd576babbfbebfec77b5ff5680e3bfd5ddfeaf6f41ffab53c7eaeef7aba0dd6eeaeeebd5b5dda00c75daf7fd5adf5fdfd1eef57f5fd6ffabfeaffefefffbfafbb77fb740001ebd6d1f57404eb47ebd6d1f575efbfd6fadf7a37f6bf5776bfb5001d76fbefabafab7ebfeffbfed5b63b4075b46d3ddef47d7d5bb5d776bdebbdaf7f7bdff6000c6bd8f6edb537b5b4007bd41d7f50103d1f5d1efbfbd7fdbb7dead004fdfb5efab41f1bf7abfffeaebffefefffb1bdef577affefeb7a3fd1803b1babfebf6edbeb5f51c76b7f7fb7f6dd7af6fefa3feadeb7f7dff6ffbd5a03e83eb5f7df6faeac1f7ea37ab7df6f7d5baf56fbaffaad000380307abaeb7b1f6aeeddeadd6fad07afb58ed63b5dbeb7ddf407a3adb5b5df7aeaeafbfffdbd5f6d39,
0x78003ef57f7f5000007bebedadb5fab007b5d7dab76d6de8dd40077b6ef501f5d1dd6c75b5fedb5f6baefb1fdfd575bbdf5dd76ba3a838f5b7a0eebaed68eb7b6baeb7d7ffda8df5eaf5f57683ada3b5bdbdebbbddef7d5a37db6b5b39,
0x1fd4007bea3afa8dfaa6d7ebb5f77d40004c1bbe83bbbebbeefdd413aefffaffffaebfd7fffdffffffffffff57ea3d5bbed001d76efbab1bdef57fd6b007476dd1b6f7bdaf7aa24ffb5ad6c01d7da3abb5d1d7db58fd127bfebab75bb47fdbbafbead1b7b7a3a0db8defaba0e8eb1e8ef3bbf5ffff553b6d6d6f5d76e8dffff5af401f513eafb6baeadbdef7f6efadf7ad383feadafd5ffff5bb5dedfbef7aeef7feaef7620001b60fabd683a0ed7b5ddd69d6ceadb7d6f7fffd5ffff7fffdbd5126d6ff7ef7b7fbefead01bb7bdf6df7ab5b3b,
0x3c00001eac1fbfeaddbbf5afd5dbefed5d5b75afabefa8ed1b75d75aeec776ef5f7dabefaed6eef5d6f5f54001d747df7da35efbed06f5f507afaebd7aef5b6faffb56ebaf6bb68ffb775ff568dd5ddbdebbbddef7d5a37db6b5b3c,
0x7837075defeda000c07b6dddf501baed756df753d75d75f6b68edb1b6d1dbd1d775d5d77f75effafabaeb7683aeba36f6f7aeef7defaba89bedb5f56ed36,
0xf007df5068dd1b5de803b46fab56b76edd7dded7db5b1eadefaead83d6dd5ff6adb768ebad1b7b7bd777bef7d5a37db6b5b37,
0x7badd13adb7413bb475bb6f6fbec1e8c6dbe3df7d8defbedf500006dd6c7b1d6edf5776ec1d8f6fabefbedf75baeedf7db7bebbb7dfb475ba8d75db46dd5dd7fffffffff506ddbd7f57e803b76bb6fb7f407a8eed5d6eaebaedaed7ffffd5dbadeb7e80ed6babbf75f6aefdc1dc4ebbd075bb5dadbbb76f7d6bd7d8eefaef7df6fbdf5f7abbbbeefbeeaf7afdabfab00013a3d68eb1eb7daee3ddebebbbda03eb47d18dd7bebfeffaaf68ebb5f6da3fbfabdd0077eadebb7f56efefbfe8f7da77f7dff5f501d1eb001d1d6dd7075eebb83a7baefffeaf418dd7da3fabdd76d6fbeeb6e80ffa0eb76fab63b6df56db476d6dbb7ab68ffa0ed7d7d683b7d776fafb5036f76fabd7dbedaea37b1db7d7d6baef6f6ada3ab77ed6c0075aeb7d5bebbdefeac1ddbab6d7dbedf7f501ed7eb6b1f6bbbefebfbfaa0f8fb577d7df7b575f7efdeb7776faf6adc776faed6ed35bbf6bfeadd7da00f7df68dd75dd7d476df5d07ebfeffba8ebaebed7d5da00027bfeffb7fdeafed47dadd1ff56bdbadf6b7d0004363683eef7dbfbefead1f7d1d8dd77fa8ffbfebfed47476eef5bed6fbfbffefebffed7f6f7debbbdd6f7edbef7bdf7fab406eaf7d5b75fb6fab5b39,
0x768fedae3fe8307aeb6edb6eb680ebaf76fbd776faf77abd7b6beadbeb77abd7dff5bbebf5bbebfabffefffdb407f7f576b6f5f5f5afffb56df5ed01daebf68dea801bfbfbfbfbfbfb576bbad01f57d7d6bbfd7b5bead76eda3ada306376beb6b53ae9efdafbfeaeaeddbdadd7dadf7f5fdbbc75b06ebadf6a1ebaebfbfafeb7dbbb7bdf56827b7bd5d7df57b531febafadaeb7be8ed1d768defb5bebd5d6deaed077eddf7afabaebed8f5bdb6d757d5f6d39]
def sixHoles1 : List Nat := [0x3debd7d6003d180000ffd40075b6baf44f5a3ea31f6ff7fa3fffe8faebdbbac06e80f5dd7fffd7fd7febd5f7d7fd6dd5d476b5800c1df5bfb7fa83a83d1f1edbc747c1dfddee8ffffa000989bf574f5ebbfdff5d75d400126edd7dbaebaffffafbfd6babb5daf6fbaeff6ffb6fa0003aef6d001d68e8ddf7f7bfea375f7edf57fdff5ad0c36e83ab6ddb475bb8ee9f6b6ee0ddf778f7df7feff5ffff7fffd56ebed1df7f57fd6bbd76d1ffad1ffff6eebead1babdaf7debaeb76bb76f5ef5debdf7bfeddbd6d75ddfbeffb7fdead07adf5bb1fabd7d6fbb756beaed36,
0xed1f5fbfbfb6b8003af46ebdaf6f5eb7575df5ebaeb6bb5ddd0776fafbeefd5da3a00fb7eaf6ffedafed5803aba3effab835d1d8edba8eb74775ed06eb63d8f7deb5b675dbeaefaed68fed6efbd6ec000075c1afaf56faebeaea27bf440031d53d1a9e9eefbb46eefb6fbf5fbfababdb5dadf5f7d58c6fafb76b63af6fea00f7ebef57f6a3b7dad0eb83d1be3f5af8ebb47d78ebdef7dff501f5f7beaddd75dbdafed77e80000ef5d7d75f57dbd007bf5f7ed5fdaa7b5a1e37c75daeef7401ffa8c4df5f57afbdf56ebafed77ebfb5fff7f7ffdfffbdf5007f5ad07521f5fff7ffd47a375defabffeda310ceba0f5ffd7ffbfffffebfffffeffffffaa37d7df576badaeddb41ffff6eebead1d1f7bebab7dab6fc7a7bf6bff57576ec75f5effaffb56dd75f6b7dfd7f6ef006eb683bbd580ed63ab1beac75637d5bafbfda3d077d1efabbd7d75b75fd7d77f7f7f5fdfd75fff7fb7dbb7bdf568ed007d75803bfffdffbfffeefea8fab6b1ff56bdb5fbbea3a3ebafaff56edb777abed75ff6debed80eb07475badbfeadf5beb4eddef5ff57beb6b5b39,
0x3d1e803e800c6dbafac07d01dbafac04f7fd5bfffebd63ad7ad77d7a3adeb5df5ebfebfeb5f6bff57ed400000001d001dad075d7000000740076b41d75c75fffffeac00001f5a00e8dd68fad1d60000fad00746eb47d68eb1d5fffeac75fdabaf7bd7b5f7ac001ebd7a3feafbea0278ff5db5f6d6f57daff47b5daef5febfeabaffafafd7bfebfed5b6fb7d7aed1ff5a3fedebead1b7aeeeff7a00ffa800fb7deafab7d5f68ea7bfeadfe8edefa8fb6bd680df5ed7df501d1bb689daef6addbd7df7daefbbbeefabaffbfea83eac1fed7fa8debff5bebdf5756bfeffaef7d757fd6bea3b5dbd7f57d75768031ea7b75daf5e809ea7b75daf5ebfffeafaeb6f6efadbd7bd7776f5ddfdfef7dfedd1efbdff7bbfef568fabda3feb59efbedbab5b3a,
0x1e03efabb5b747afeefeaba3bfff563abaeb5d5b6ed1d6d1b7b7bd777bef7d5a37db6b5b3d,
0x1edebeb0001f5d77ebfd475ff56befa8038df5faebfeb476befa8fabb5daed757aebfdff501bfdff51d1d75a0ed75b1b01d5d75afb5feffaffb56eb75da3a3bd7d5a36f5efbd1daebdebdebbd7bef7fd8ebad757aefefbbfef568faef7ddbab5b3f,
0xdc7d01dfeffabbdfb7d5bfa836da3001b07d5d75affffbfffeabfabafb5db4007d5f56d638757ebab0075d63aed6eb6fabead6f6b77d0001d01d6d1d75bdeaebb5bfa8ddabbb7bd777bbdefab4763afb6d6beaed40,
0x1e000dd768f5defbefa8dbb5daedd75ddafbdf5740747bd6baeb4744f7fdff7fd7fdff7575ebfeaed01ff7befb5f574600eae8eaebaefabaebbbfd5bac7c7b46b6f1f5f5defdbef7d58dbdbdebbbddef7d5a37db6b5b37,
0x1f6b600000377a8fafbafa3bd6c1ddaeba3b75d7daededfb50075d60e0ef5a35dbd8ec7d46fab7dea3aebd1f47faddf7789bfeaf6fbbf60c6ebab6ef77fd5daea3eaf6bfefffaeaed7d41e0def4075a3a3b5f6d63ea37bdbdb7fda8009eba0db7d7deafb683777bdff51dbed6d76df7ea0f7aea3b5daeddd76bf76b7dae8d7ad75b76dd5fb5db76ebaeb7fbbdff5ffbab6c1f406bb47775deef7d776f06ddbdbdf5d5d76d7df5d5f6daeddadbda3bdf51debead1b7ddbed1daf7bd7bddbfeddf7ddefaba809bdbeaf5efa8fb5ff6dd5f56ed3a,
0x3abeaddefbebf507bbd47bd401d1d1db5edddbd10375aebef47f576baea0edb475f51daf7b63ed60eeaebafbd1badd7d75efbefb501d1d75baed777d5febfbfafeffeebafeffefeffefeffeeb7ffdfff7f6b6bfab7bf7f7f756db0758ee0ef5d6bfaba087fad8ffabb8dbadb5fd5d63b80edddabad7f575dded800fb5d6ed1faeaed75baffabb406d80275daebb5bed5feba0e8f6fad809effabbada3ad1edd75636f636ddbd75b6eb7f57ffdfdfff6ddefbd77783fd7d6fbdbef7bdf7fab418df6d76beaedb5fb6fab5b39,
0x2076bfffbd5fffff7ffffdd5bfab77401bed6003bfd5f569fed7d47deaeafdf56c007d1fed60df6b001ff6ff57d5a7fb5f51f7df6aeafdf56dfc779ef6bfea3b1eedadddf7efebffed01fdf5fbebdbb6fae8093b476fec76fddbbfd75b5eebdf5ff7fdff7fd77fbfeffbfebef7dff7fdff7fd7defbfef7dabaebae8377d6ff7fdff7fd7d5daeb1beadbbdea36eefdfbd6fbd6d7b760000003ada3adbb7d47affebffea80feb5fff5fff558ff5a9fadf5bbfebbdef77ffffffbeffff5476ed1d40740751d76b6dd53dbadaebd1d75ebdff7fdff57576bb76d7daffbfeffb7d5a7ebd1f57db463675fdffff7fffdffff5ffff7fffdffff6adb768ffffb7afab46dedef5dde037b580dbf68ded6fdb077d6bb5bb5f63eb6dbbfabffefefffb6ef7debbbdf7bead183add1d7b5f6dd75dafdb6b5b36,
0x78003ed75d6c0076ba8f6debdaf6bebd75d7aeaddff57683aeb5db58dbdbdebbbddef7d5a37db6b5b37,
0x1b80fffbffeafb5b1ed63ebbab75ac7ad6eb7d5d5b6bfffffed5b7b5fed76d1d75b46eaeedef5ddeef7bead1d7db6b5b3a,
0x3c01d5feffabaeafab07fd5a3adb5ffff7fffd501ff5007ab46ebab6ebaeadaef568c60eb7575756b7d7d5da0eb68eb7b7bd777bef7d5a37db6b5b3a,
0x1faffae800f7dd1ea3a30600edb47a89831dfebf7efdafac06036beabb5d5b46dd41b6bb757da8fb57475fdfded777abeb46306fd757ac01defabadbed68df5f5bebed4075eafbeefab76d755ebfed5b63b4075b46d3ebd5c10dd58fabab5f5bebd7edbd007d5df5d5da8eaeadbeddf575d6fabd7d1ebb5ef5dd7d1dd7aefbefbdfdbddfec1b37bef7fdbfef5683dad683befadbebab5b3d,
0x1da3740010ed6dbaebad6d7d5f5001f6badba026eadd77ab6b6b6b6d756d8377add7beb475b46ebdfbf7af577603ddac07d68dbb5dd76bdd76bdf7df6f51db44c7d4777df6bedfd5add6eafff56d7abaa4d7d5aebf6bd5d5bea3ada3aed6bafbfd7bebdf57bd7adf6fbefaf5edde3eaf5aed1babbbdef7bd777fab40768faf6fb6fb7ab5b3b,
0xf7b5f6b01f7d5f6d6dfd7fd5f5ff56bb5b476bb5bb5b6b757fdab6c7dadda03ada360371ed7bb7fda3b77683a3afb576ac7ad8f6eaed7bd7bddedbfedf63df77bead07b5f5b5fedbab5b3a,
0x1fdb401ffdffd576b1bbbbfdfd5b80003d000077dfbffffffead63a8dd580ec01d01d5ac7475bad6fba36fb7f57756dd6ebfbaba9bbddfd506ebea3837b76febfab76d04eeebbb5627d5bbaeadf5c7ab7df69eadf77ed52778dedffd7d5befb7deed5fad001ba00c1bfeadbeafda80edeedfefbfeab0006f6beadd8376eaef77fdf7feab7701d10ebb5dfea03eaeebab6d1ebabb5d5b756b75f57dfb500006daebaedbbfabeab7d75f77d5f6ebeb5a0301d41b776bef6aed6eedff55bafa8c6edebabdf6babbeb77dfd400076df75ab475b5de3776fabedafab07da8f5f5bbefb7d51b77577fbfeffb563ed6daef7d7b57ebaf5f51f7d5bba83ada3b6d07aaddadd5dd71d75b5d5dbb7680fabea36bafb5dbdfd7f7f5fd6fb71ff55f5aec76baebabdaedaeda03ad78003aeda0fb506d63eac756d01baf7f5fff7f57deadf7f5fdbb76f7bead1db477b63ed75756ed38,
0x7dabead1dda807d76b475f5f7f51dd80fb5d746fa8fabeaf74001daf5d06dfabed7bbf7f6ff7dff5401b5d58ead6bb5bedb1d746ebf401d4768eaedadd7eec7576fdddaeeefabfaffeaf5faeaed01ff54000741d1daea003abdf506ebdf51baf7df7df7df6af51f5af51bafaf5ee3b5efafadf5beafdfaadd00000075d76edefea00fb75bdd41f6eeffafadf5ea000f568efaebabaeb6dddbebb7bdef5f7bf7406feaedbabeffa3aeedd77bed77d6800ed13b47dff577aedef7b7ea0eaeb7fdabbebabdbbb7d5dd07501daed75d6fab776bad75b5affa8ebfd07475bb7d5bebf6fdbda83ef5af7d075636bb5bbabbbad7da835ebb57fd0075d7d5f5bebefdb75f6eeb400006daeda3b41ff576befabb5f6d007af58defdaf5e8dfdf7d5b1f6af5dbaeafadee8ebad6eafbfea83baeb475ae8c6db7faffb51daf476daffabd475d476bb76bbbeafabefaeaf7d680000faf5f5add75757abd7aa03eadaed7eadaf47fbfeaebdb47fdaba8faff57dfbf7af57760000fabaf751dbebadf501d7eb46dd5badefebff5bf51df47d06c6ddab7d5dd7fd5a03eb401daed751f5747d76b7d5ebb501bab6d6eaebd5efbea003aeedf5dbed47da00ebb68ebb6db757dab680375dbeafadf746ebb5dafb75f77d575d476ea3aed76afabd475d47da8deb5efab5dabb7576bad777d407d1d5addbafd7fd5da000eadd40768eddf501d768eeb6bd01d1f7d5aed7d5baebbb5ebfeafa80c06f6b7adaf5f6f507d6b7df5d5fabfeb777beafb7bedefabefbef51babefa3aed6ebafbd7dbb0757d6beb5d6bed6eefafbed7b77efbebd7b7780fad75007da03b5f506ebbd7ad6bebeb5f6aeaebadef7bdedeff5680ed1f6fb6fab5b38,
0x1ef6bed60036d60275dd5b7fbed01eb001f56d76bbaf6e8eddf5adeffbedff7ab401eb1d5e80003a00ea3a31d689effaffffbfffeeadd63b6bb407dada36087dbab683fffdbfed68ff5ffff6adffb6eadb7d5d776ffb406ee8d689effbed6f5f68eb7477d6d7daf7af7bbdb7fdbec7577ddefaba803dafbeaff6dd5f56ed36,
0x1e03bdf57defaeadeaf501d6b7a03aeb5bd7df55ff7fd56badda3a03abfeffaeaed1fb475ebed5baf475dadf5d1badf5d763aed6faebb76d07ad7dafb6fb6efb6eedff56f51b7b7bd777bef7d5a37db6b5b3c,
0x1e003efabedad83e83f57b5bf5f5683feae8eba00000f6d1f5affab63eb5d7dabfed58efabb75f57683ada0ffbfeffbfeffb51fbeaedb41d60fb757756bead1daedf6ea00000e838ebaf6f51b80eff57fab6fa8ea3ed5d75ddb7dbfeddb7dba8eb5aeddf7ddf7befbee0eb5d6edefbeefbb7befb7fd7fdff6aeddb5d5ddbdebbbddef7d5a37db6b5b38,
0xfedae00fbeafb6b18eba31ddd6d8e8dbed5ff6a375ebea3b5d6eea0eb68ed006e3bdafebfaa31d7bdead76ec7fda8dd5bbdfd7f6ef76f7bead1db5dedbab5b37,
0x3fbfbb5f6b001f6bac77aeb6bbd68fd750776b47db5ff5075db4000013def55d6d07dead1c1bb6fb7b5aedbdfdfdffbffaffffffab77effeb6dbeff683b01da3b77575beadc7746b6bafaef56f5d7affbfebfebafaf5b40075d75bea3ef475dbaefdbaeebd1b776f7affa89bb5dbddadd7bd7fd6fadf7f77f6dfff7fb7d83777bbdf5680ddac6fb6fb6fb56ed0127d47faffd6bebfeaddbaed76bbfedb7edbab5b3d,
0xeb803efabac603d75d7dabed58dd75aea37d1bad76eebeaedb41d6d1daed5ddbbb7aeef77bdf568ed7db6b5b38,
0xf1d5e803df7daeebaeebea3adaedaeddd683f5ff7fdd47d7576b5dafabb40001b7683b6bb57bdadf5d76b6dd5bbb5837fafefeabed6d1f56bdbdebbbddef7d5ff6a037db6bef56ed38,
0xf5bba000eb7741bbb0746ddb75f1ddd7ddec71d75deef7d77befb7dfea00ee8ebb5d75dd776d71d75d75d7ddefb5ff5f7beffbd7f5ff55db7b5001ebef7d1efbedf5f6d007fd6bedaffaefd7fd56a78f1efbed756d00f6b47abd7a36ded5b001dbbbdf7d4063bb7d463776beddafab01ddbb6bfeffbfed5b6ed1fdfd5dad1b7b7476fabab76ba0efaba009f518ff404fa8c7faffbfeaeaddaebdddf7afed7b7bef5dde99edf57da8f6fafb7db7d5eb7b7dfbdf7fab406dfb6fab5b3a,
0xf01836db7bd1f5d6edef5d6f7df6ebbc7bebef7defa831f57b5f57bdda31d78dddaeff7fd01f56f763777ebfeffaffbfebabefbfab0006f5dac3760ddbbd5ef7df7df7dbeff7dfeffbfeffbfeffaadd6ed1ff7fbfeaead1b7b7bd777bef7d5a37db6b5b37,
0x7db75f7ffdddfbbbeabd7bda37dae8003daefd5f55d4741b6edd5efda80ec1d6e83abaf5d126df7ed475eafada03d756d7fd401d6ea3a31efdabad7dafbd400000012493d1ff7fdffff575eaeb07fbfffea9fffeadf51f5edfaeaef50076badbaf5eb75e0eb6e8ebbea036fadbd7b7b6bd7adc7daefadd47dbf5d5bb5d6f7bd583eb6fd746eedf575063ea26bebdf5efabbdf5409e8e36ebbfd7fdaeb7d5f6d7a00037475de8fb5d6faea0fd7575aed7d475da0000f41d6ffaffb5d768ff7fd5aea3eac001aeb5837637fae809effadd5a75fd7b7d757bb7fda03775dbf5d58dba00daeaeaf4075dfaeba83d01beaeaeebb7db60efd6ba037d580daedfaeac6dd7bbbef5fde8ef5beb6fab8fb5d6df7afb41f6bed6fabbdfb5efab75baebdedef76ffb075d6ddbdba3d01bddb7d75d7bd7bdddbfedf6875a03feadc7addafafad136d75d6a7fd5dc76d756f7d7df74f7ddef7beeff57da800fad76bdaffdbed7fb6ffb7abbd5aed3b,
0x3a36efb46fbd5ed01eb6b1bac63a36daed7d47b1ec76ddadd6ed6b75f5addddfd5fb5077b5daea03a80ebbed076b418dd1d5f57aedefabc75df6beaf5bc1d41dbad6b7d5fdabbd6eb740076c63758ebb5ed7bebfef575e835d6bae8daf5eb76bdbef5f6aedebab6bea0e8ed8ec07d75bdb47a0e8dbfea03e8ddaff46f5eb6bfd01dd6d7dff51eb7ddbf63b7bb77dfbf6faba03af5db41d77fd477a3feaeb75ebbd1d75beffabeddefdb47bb6ef6df77ddfb7beaed6b6bbfd5f7efd6d7da00fb4049b5beffb5befbea0dd7afb7576ed7d5d6fad0758df6bed6bfeffbfed5d5d6bb5f5768376f5fe3fdff57f55f6b68fab5ec1db5eb76dac1efab6003ba0edaf5bb6d60f7d5baeefb7dabadaebaeebd01d6bad06fafbeb7d5ad1db53aeb5ebfeaedef7d6fbfafffb5fdfd777debbbc63a377db77bdef77bfd5a0307575db75adf6fb6fab5b36,
0x75e8ddaeed6dbffb776803bba8f68ea37efd57f7abbc01f6eaf5b477dfd1bd8db7d5daeedebb751dedbad75ffd1d75ffd7d77ff51d7addd6fa8fb5af6bf7ebdbf6a00f47a0f5ddad18ffc7feffebffbffbffbffabf7b443aa75c636eadf5ebffbffefefeafef6bed7f5dfdb4704318dd6d6836c0076f76803f6adeed7df7dfab77a83adfd7d75bfd7d75bf5756f6b007df576b6eb68ddd1bbad7fdab6c75dda0dd6dadffaffeab1d7bdea3ada31d6ea38efab5dfead760dbbf7d7ff55bbd406dddeba037d5bbbefb5775ded6bd7aa3aed6bb5d7000768f1d7d7bf6bb576b7affb501d6ed1d1baeff57dadddf46eef7ffbfffebbfdff5ffff6ba03b5d7a03eb5bb5bbbeeff41ebb5bbbeeff5ff6beafbed7aa3f576b41f5bb5a3af6b76ad75afab7adb7d5daedf43adaed75f5f5add53eba75dfb7dfebfed76efdbf6803f7fdffaadb74076bbd7d6fbd6faed63adadf7f5fd80df5ddf5fdfd776fb6ddffbfbffefffdfdfff6fffdedfdefbfb0180faf5bd75da75d777dfef7dfedf7fbd5a0edd6d00638ed75f1badf5bbb7fdebab5b3a,
0xdc04c6fabda21c4df54ded7fffdaffb5aebfb401b7d07daeb6fa8341d5d5c6f7ed7fd757aeadbfeaeda03efb5f5a3ada375776f7aeef77bdf57501bedb5f56ed36,
0x76b800df568f60d1daeddada71b7adbda00eafefeaeac75bab747aeb1b756ebaeaeef7eff5ff7fdffff577abfffeffffffffaf5debdfafaeed60eafbd5dbbb47fdb41b75f5d5ba3a3afaddd7dababed7d7dd75ff6f5eeed7ea3ed75eaf68eaeb6d7eadeb7eb7fd6ed77addffdfd4007fffd46003ba3eb5d6dadeebbb77a0ebbea0f5f6b5aedf7d743b5ddf575daed776fafb76f5b407da3aba0eeb5ddbad758000eddd6d07d5eaeb5bbfad1f68eebb7d5daea003fef56beb5f6d7d5d7beb400074075bff57fdaeb5d75a3eaffaf5776fbedebbbddef7d5d4076bedb5f56ed37,
0x1b800ed6dd7fa803eac13adba346dd1dbbd5b7d41b5befbea375aed776beaea0ed63dad018dd75affbfeffb56baffabb680000dd6b5beac0076b701ddebdff5df75768eb7bebad600eb475756ed7fabfed6beae8eb7bebad60ebab7d5d6beaebbd400075d68eb763d8edf5dd5dbaedbdeafad01f6b47b7d6deaedd76def57d6bb40637d6fbefabadd75d06efbeaebd6ebaebabeafabfafebfad006371bbb013dff5f56d7fbfeffb5f6bfb6ba8dd5ddbdebbbddef7d5a37db6b5b3a]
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
def exponents (w z p : ℕ) : Exponents :=
  ((p+1).factorization 2, (p+1).factorization w, (p+1).factorization z)
def value (w z : ℕ) (x : Exponents) : ℕ := 2^x.1 * w^x.2.1 * z^x.2.2
def terminal (w z p : ℕ) : Prop := (p+1).primeFactors ⊆ {2,w,z}
theorem reconstruct {w z p : ℕ} (hw : 2 < w) (hz : w < z) (hp : terminal w z p) :
    p+1 = value w z (exponents w z p) := by
  have h₂w : (2 : ℕ) ≠ w := by omega
  have h₂z : (2 : ℕ) ≠ z := by omega
  have hwz : w ≠ z := by omega
  calc
    p+1 = ∏ q ∈ (p+1).primeFactors, q ^ (p+1).factorization q :=
      Nat.prod_primeFactors_pow_factorization (Nat.succ_ne_zero _)
    _ = ∏ q ∈ ({2,w,z} : Finset ℕ), q ^ (p+1).factorization q := by
      apply Finset.prod_subset hp
      intro q _ hq
      have hzero : (p+1).factorization q = 0 := by
        apply Finsupp.notMem_support_iff.mp
        simpa only [Nat.support_factorization] using hq
      simp [hzero]
    _ = _ := by simp [value, exponents, h₂w, h₂z, hwz, mul_assoc]
theorem index_injOn {w z : ℕ} (hw : 2 < w) (hz : w < z) :
    Set.InjOn (exponents w z) {p | terminal w z p} := by
  intro p hp q hq h
  have hsum := (reconstruct hw hz hp).trans ((congrArg (value w z) h).trans
    (reconstruct hw hz hq).symm)
  exact Nat.succ.inj hsum
theorem positive_binary_index {w z p : ℕ} (h : 2 ∣ p+1) :
    0 < (exponents w z p).1 :=
  Nat.prime_two.factorization_pos_of_dvd (Nat.succ_ne_zero _) h
def enumerated (w K I : ℕ) (possible : ℕ → Bool) : Finset ℕ :=
  (((Finset.range K).product (Finset.range (I+1))).image
    (fun x : ℕ × ℕ => 2^(x.1+1) * w^x.2 - 1)).filter (fun p => possible p = true)
def omitted (K I : ℕ) (x : Exponents) : Prop :=
  0 < x.2.2 ∨ (x.2.2 = 0 ∧ I < x.2.1) ∨
    (x.2.2 = 0 ∧ x.2.1 ≤ I ∧ K < x.1)
theorem enumerated_or_omitted {w z p K I : ℕ} {possible : ℕ → Bool}
    (hw : 2 < w) (hz : w < z) (hp : terminal w z p)
    (evenSucc : 2 ∣ p+1) (accepted : possible p = true) :
    p ∈ enumerated w K I possible ∨ omitted K I (exponents w z p) := by
  let x := exponents w z p
  have hpositive : 0 < x.1 := positive_binary_index (w := w) (z := z) evenSucc
  have hrec : p+1 = value w z x := reconstruct hw hz hp
  by_cases hj : 0 < x.2.2
  · exact Or.inr (Or.inl hj)
  have hj0 : x.2.2 = 0 := by omega
  by_cases hi : I < x.2.1
  · exact Or.inr (Or.inr (Or.inl ⟨hj0, hi⟩))
  have hi' : x.2.1 ≤ I := by omega
  by_cases hk : K < x.1
  · exact Or.inr (Or.inr (Or.inr ⟨hj0, hi', hk⟩))
  left
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_image.mpr ⟨(x.1-1,x.2.1), ?_, ?_⟩, accepted⟩
  · exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
      Finset.mem_range.mpr (by omega)⟩
  · change 2 ^ (x.1 - 1 + 1) * w ^ x.2.1 - 1 = p
    have hx : x.1 - 1 + 1 = x.1 := by omega
    rw [hx]
    simp only [value, hj0, pow_zero, mul_one] at hrec
    omega
theorem sum_le_index_cover {w z : ℕ} (hw : 2 < w) (hz : w < z)
    (donors : Finset ℕ) (cover : Finset Exponents)
    (supported : ∀ p ∈ donors, terminal w z p)
    (covered : ∀ p ∈ donors, exponents w z p ∈ cover)
    {M : Type*} [AddCommMonoid M] [Preorder M] [AddLeftMono M]
    (weight : Exponents → M) (nonneg : ∀ x ∈ cover, 0 ≤ weight x) :
    ∑ p ∈ donors, weight (exponents w z p) ≤ ∑ x ∈ cover, weight x := by
  calc
    _ = ∑ x ∈ donors.image (exponents w z), weight x := by
      apply Eq.symm
      apply Finset.sum_image
      intro p hp q hq hpq
      exact index_injOn hw hz (supported p hp) (supported q hq) hpq
    _ ≤ _ := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro x hx
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
        exact covered p hp
      · exact fun x hx _ => nonneg x hx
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
theorem stripped_iff_terminal {w z p : ℕ} (hw : w.Prime) (hz : z.Prime) :
    OrdinaryProduct.strip w z (p+1) = 1 ↔ WitegTerminalCoverage.terminal w z p := by
  change WitegStripSupport.residual w z (p+1) = 1 ↔ (p+1).primeFactors ⊆ {2,w,z}
  exact WitegStripSupport.residual_one_iff (Nat.succ_ne_zero p) hw hz
theorem ordinary_abundance {tags pending : List ℕ} {L Z w z : ℕ} {permit : ℕ → Bool}
    (hL : 2 ≤ L) (evenL : L % 2 = 0)
    (hw : w.Prime) (hz : z.Prime) (hw2 : w ≠ 2) (hz2 : z ≠ 2) (hzw : z ≠ w)
    (zFloor : min L Z ≤ z)
    (poolDistinct : (tags ++ pending).Nodup)
    (prime : ∀ q ∈ tags ++ pending, q.Prime)
    (ledger : (pending.map (fun p => OrdinaryProduct.strip w z (p+1))).prod ∣ tags.prod * pending.prod)
    (ground : ∀ p ∈ pending, L ≤ p ∧ permit p = true ∧ 2 ∣ p+1) :
    product (fun p => ratio (max 2 p)) pending ≤
      product (cost tags fun q => max (max L (2*q-1)) (tagFloor L Z w tags permit q)) tags *
      product (fun p => if WitegTerminalCoverage.terminal w z p then cap (max 2 p) else 1) pending := by
  have ready (p : ℕ) (hp : p ∈ pending) :
      L ≤ p ∧ permit p = true ∧ ∃ k i j : ℕ, 0 < k ∧
        (w^i * (z^j * OrdinaryProduct.strip w z (p+1))) % 2 = 1 ∧
        p+1 = 2^k * (w^i * (z^j * OrdinaryProduct.strip w z (p+1))) ∧
        (0 < j → min L Z ≤ z) := by
    obtain ⟨lo,permitted,even⟩ := ground p hp
    obtain ⟨positive,odd,form⟩ := WitegStripSupport.split_successor hw2 hz2 hzw even
    refine ⟨lo,permitted,(p+1).factorization 2,(p+1).factorization w,(p+1).factorization z,
      positive,?_,?_,fun _ => zFloor⟩
    · exact odd
    · exact form
  have bound := WitegAllocatedMass.residual_abundance (fun p => OrdinaryProduct.strip w z (p+1))
    hL evenL hw.two_le poolDistinct (fun q h => (prime q h).two_le)
    (fun q h d => (Nat.dvd_prime (prime q h)).mp) ledger ready
  simpa only [stripped_iff_terminal hw hz] using bound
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
private theorem odd_power_mod_three (j : Nat) : 2 ^ (2*j+1) % 3 = 2 := by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [show 2*(j+1)+1 = (2*j+1)+2 by omega, Nat.pow_add, Nat.mul_mod, ih]
theorem terminal_even_exponent {p z k : Nat} (hp : 3 < p)
    (prime : ∀ d, d ∣ p → d=1 ∨ d=p) (hz : z % 3 = 2)
    (terminal : p+1 = 2^k*z) : k % 2 = 0 := by
  by_cases even : k % 2 = 0
  · exact even
  · have odd : k = 2 * (k/2) + 1 := by omega
    have residue : 2^k % 3 = 2 :=
      (congrArg (fun n : Nat => 2^n % 3) odd).trans (odd_power_mod_three _)
    have h := congrArg (· % 3) terminal
    change (p+1)%3 = (2^k*z)%3 at h
    rw [Nat.mul_mod, residue, hz] at h
    have hdiv : 3 ∣ p := Nat.dvd_of_mod_eq_zero (by omega)
    obtain h | h := prime 3 hdiv <;> omega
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
theorem kernel_strict {u v w : Nat} (hv : 0 < v) (hw : 0 < w) :
    u*v*w < (u+1)*(v+1)*(w+1) := by
  have h := Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self u) hv) hw
  exact Nat.lt_of_lt_of_le h (Nat.mul_le_mul (Nat.mul_le_mul_left (u+1) (Nat.le_succ v)) (Nat.le_succ w))
end WitegBalance
end

section
namespace WitegForest
theorem factor_value (n : Nat) : Fraction.value (factor n) = ((n+1 : Nat) : Rat) / n := by
  exact Fraction.value_eq_div _
theorem target_value : Fraction.value target = (4196191 : Rat) / 4194304 := by
  exact Fraction.value_eq_div _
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
