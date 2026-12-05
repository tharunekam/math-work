import Init.Data.Rat.Lemmas

noncomputable section

local notation "ℕ" => Nat

local notation "ℚ" => Rat

set_option maxHeartbeats 100000000

set_option maxRecDepth 100000

namespace Nat
def factorial : ℕ → ℕ
  | 0 => 1
  | succ n => succ n * factorial n
end Nat

namespace EuclideanMidpointRigidity.Jet

inductive Tree where
  | direction
  | k (u v : Tree)
  | j (p u v : Tree)
  | hess (p q u v : Tree)
  | third (p q r u v : Tree)
  | fourth (p q r s u v : Tree)
  deriving DecidableEq, Inhabited, Repr

/-- Preorder traversal. The constructor fixes the arity of each node. -/
def Tree.code : Tree → List ℕ
  | .direction => [0]
  | .k u v => 1 :: (u.code ++ v.code)
  | .j p u v => 2 :: (p.code ++ u.code ++ v.code)
  | .hess p q u v => 3 :: (p.code ++ q.code ++ u.code ++ v.code)
  | .third p q r u v => 4 :: (p.code ++ q.code ++ r.code ++ u.code ++ v.code)
  | .fourth p q r s u v => 5 :: (p.code ++ q.code ++ r.code ++ s.code ++ u.code ++ v.code)

def lexLE : List ℕ → List ℕ → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => if a = b then lexLE as bs else decide (a < b)

def insertTree (x : Tree) : List Tree → List Tree
  | [] => [x]
  | y :: ys => if lexLE x.code y.code then x :: y :: ys else y :: insertTree x ys

def branch (spatial : List Tree) (l r : Tree) : Option Tree :=
  match spatial with
  | [] => some (.k l r)
  | [a] => some (.j a l r)
  | [a,b] => some (.hess a b l r)
  | [a,b,c] => some (.third a b c l r)
  | [a,b,c,d] => some (.fourth a b c d l r)
  | _ => none

/-- Build the canonical representative under the two input symmetries. -/
def product (spatial : List Tree) (u v : Tree) : Option Tree :=
  let args := spatial.foldr insertTree []
  if lexLE u.code v.code then branch args u v else branch args v u

structure Term where
  tree : Tree
  power : ℕ
  coeff : ℚ
  deriving DecidableEq, Inhabited, Repr

abbrev TimePolynomial := List Term

def combine (m : Term) : TimePolynomial → TimePolynomial
  | [] => if m.coeff = 0 then [] else [m]
  | n :: ns =>
    if m.tree = n.tree ∧ m.power = n.power then
      if m.coeff + n.coeff = 0 then ns else {m with coeff := m.coeff+n.coeff} :: ns
    else n :: combine m ns

def collect (p : TimePolynomial) : TimePolynomial := p.foldr combine []

def scale (s : ℚ) (p : TimePolynomial) : TimePolynomial :=
  p.map (fun m ↦ {m with coeff := s*m.coeff})

def same (p q : TimePolynomial) : Bool := (collect (p ++ scale (-1) q)).isEmpty

def differentiate (p : TimePolynomial) : TimePolynomial :=
  p.filterMap fun m ↦ if m.power = 0 then none else
    some {m with power := m.power-1, coeff := m.coeff*m.power}

def atTime (p : TimePolynomial) (t : ℚ) : TimePolynomial :=
  collect (p.map (fun m ↦ {m with power := 0, coeff := m.coeff*t^m.power}))

/-- The inverse of the second time derivative with zero data at `±1`. -/
def dirichlet (p : TimePolynomial) : TimePolynomial :=
  collect (p.flatMap fun m ↦
    let k : ℕ := m.power+2
    let a := m.coeff/((k:ℚ)*(k-1))
    [⟨m.tree,k,a⟩,⟨m.tree,k%2,-a⟩])



def compositions : ℕ → ℕ → List (List ℕ)
  | n, 0 => if n = 0 then [[]] else []
  | n, k+1 => (List.range n).flatMap fun i ↦
      (compositions (n-(i+1)) k).map ((i+1) :: ·)

def choices {α : Type _} : List (List α) → List (List α)
  | [] => [[]]
  | p :: ps => p.flatMap fun m ↦ (choices ps).map (m :: ·)

def productTerm (ps : List Term) (u v : Term) : Option Term := do
  let tree ← product (ps.map Term.tree) u.tree v.tree
  return ⟨tree,(ps.map Term.power).sum+u.power+v.power,(ps.map Term.coeff).prod*u.coeff*v.coeff⟩

def applyProduct (positions : List TimePolynomial) (left right : TimePolynomial) : TimePolynomial :=
  (choices positions).flatMap fun ps ↦
    left.flatMap fun u ↦ right.filterMap (productTerm ps u)

def forcing (σ : ℚ) (paths : List TimePolynomial) (n : ℕ) : TimePolynomial :=
  collect ((List.range (n-1)).flatMap fun s ↦
    (compositions n (s+2)).flatMap fun ds ↦
      let positions := (ds.take s).map (fun j ↦ paths[j]?.getD [])
      match ds.drop s with
      | [i,j] => scale (-σ/(s.factorial:ℚ))
          (applyProduct positions (differentiate (paths[i]?.getD [])) (differentiate (paths[j]?.getD [])))
      | _ => [])

def signedPaths (σ : ℚ) : List TimePolynomial :=
  [2,3,4,5,6].foldl (fun paths n ↦ paths ++ [dirichlet (forcing σ paths n)])
    [[],[⟨.direction,1,1⟩]]

def midpointCoefficient (n : ℕ) : TimePolynomial :=
  collect (atTime ((signedPaths 1)[n]?.getD []) 0 ++ atTime ((signedPaths (-1))[n]?.getD []) 0)

/-- Check the ODE and both endpoint values independently of the integration
formula, for every nontrivial coefficient of a single sign. -/
def boundaryEquations (σ : ℚ) : Bool :=
  let paths := signedPaths σ
  [2,3,4,5,6].all fun n ↦
    let p := paths[n]?.getD []
    same (differentiate (differentiate p)) (forcing σ paths n) &&
      same (atTime p (-1)) [] && same (atTime p 1) []

end EuclideanMidpointRigidity.Jet

namespace EuclideanMidpointRigidity.Jet
set_option maxHeartbeats 1000000

private theorem composition_data (n k : Nat) (ds : List Nat)
    (h : ds ∈ compositions n k) :
    ds.length = k ∧ ds.sum = n ∧ ∀ j ∈ ds, 0 < j := by
  induction k generalizing n ds with
  | zero =>
    by_cases hn : n = 0
    · subst n
      simp [compositions] at h
      subst ds
      simp
    · simp [compositions, hn] at h
  | succ k ih =>
    simp only [compositions, List.mem_flatMap, List.mem_map, List.mem_range] at h
    obtain ⟨i, hi, rest, hr, rfl⟩ := h
    obtain ⟨hlen, hsum, hpos⟩ := ih _ _ hr
    refine ⟨by simp [hlen], ?_, ?_⟩
    · simp only [List.sum_cons, hsum]
      omega
    · intro j hj
      rcases List.mem_cons.mp hj with rfl | hj
      · omega
      · exact hpos j hj

private theorem length_le_positive_sum (ds : List Nat) (hpos : ∀ j ∈ ds, 0 < j) :
    ds.length ≤ ds.sum := by
  induction ds with
  | nil => simp
  | cons a ds ih =>
    have ha := hpos a (List.mem_cons_self ..)
    have h := ih (fun j hj ↦ hpos j (List.mem_cons_of_mem _ hj))
    simp only [List.length_cons, List.sum_cons]
    omega

private theorem member_le_nat_sum (ds : List Nat) (j : Nat) (hj : j ∈ ds) :
    j ≤ ds.sum := by
  induction ds with
  | nil => simp at hj
  | cons a ds ih =>
    simp only [List.sum_cons]
    rcases List.mem_cons.mp hj with rfl | h
    · omega
    · have := ih h
      omega

theorem positive_composition_member_lt (n s : Nat) (ds : List Nat)
    (hds : ds ∈ compositions n (s+2)) (j : Nat) (hj : j ∈ ds) : j < n := by
  obtain ⟨hl, hs, hp⟩ := composition_data _ _ _ hds
  cases ds with
  | nil => simp at hj
  | cons a ds =>
    have ha := hp a (List.mem_cons_self ..)
    have htail := length_le_positive_sum ds (fun i hi ↦ hp i (List.mem_cons_of_mem _ hi))
    simp only [List.length_cons] at hl
    simp only [List.sum_cons] at hs
    rcases List.mem_cons.mp hj with rfl | hj
    · omega
    · have := member_le_nat_sum ds j hj
      omega


private theorem flatMap_agree {α β : Type} (xs : List α) (f g : α → List β)
    (agree : ∀ a ∈ xs, f a = g a) : xs.flatMap f = xs.flatMap g := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.flatMap_cons]
    rw [agree a (List.mem_cons_self ..), ih (fun j hj ↦ agree j (List.mem_cons_of_mem _ hj))]

theorem forcing_agrees_below (σ : Rat) (p q : List TimePolynomial) (n : Nat)
    (agree : ∀ j < n, p[j]? = q[j]?) : forcing σ p n = forcing σ q n := by
  unfold forcing
  apply congrArg collect
  apply flatMap_agree
  intro s _
  apply flatMap_agree
  intro ds hds
  have hget (j : Nat) (hj : j ∈ ds) : (p[j]?).getD [] = (q[j]?).getD [] :=
    congrArg (fun e : Option TimePolynomial ↦ e.getD [])
      (agree j (positive_composition_member_lt n s ds hds j hj))
  have hpos : (ds.take s).map (fun j ↦ (p[j]?).getD []) =
      (ds.take s).map (fun j ↦ (q[j]?).getD []) :=
    List.map_congr_left (fun j hj ↦ hget j (List.mem_of_mem_take hj))
  dsimp only
  rw [hpos]
  generalize hd : ds.drop s = tail
  cases tail with
  | nil => rfl
  | cons i tail =>
    cases tail with
    | nil => rfl
    | cons j tail =>
      cases tail with
      | cons k rest => rfl
      | nil =>
        have hi : i ∈ ds.drop s := by rw [hd]; simp
        have hj : j ∈ ds.drop s := by rw [hd]; simp
        dsimp only
        rw [hget i (List.mem_of_mem_drop hi), hget j (List.mem_of_mem_drop hj)]

theorem forcing_on_prefix (σ : Rat) (initial later : List TimePolynomial) (n : Nat)
    (hn : n ≤ initial.length) :
    forcing σ (initial ++ later) n = forcing σ initial n := by
  apply forcing_agrees_below
  intro j hj
  exact List.getElem?_append_left (Nat.lt_of_lt_of_le hj hn)


end EuclideanMidpointRigidity.Jet

noncomputable section
namespace EuclideanMidpointRigidity.Jet.DirichletNormal
set_option maxHeartbeats 1000000

abbrev Key := Tree × Nat

def key (m : Term) : Key := (m.tree,m.power)

def valuation (w : Key → Rat) : TimePolynomial → Rat
  | [] => 0
  | m :: ms => m.coeff * w (key m) + valuation w ms

def normal : TimePolynomial → Prop
  | [] => True
  | m :: ms => m.coeff ≠ 0 ∧ (∀ x ∈ ms, key x ≠ key m) ∧ normal ms

private theorem key_eq {a b : Term} (h : a.tree = b.tree ∧ a.power = b.power) :
    key a = key b := Prod.ext h.1 h.2

private theorem key_ne {a b : Term} (h : ¬(a.tree = b.tree ∧ a.power = b.power)) :
    key a ≠ key b := by
  intro e
  exact h ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩

theorem valuation_combine (w : Key → Rat) (m : Term) (p : TimePolynomial) :
    valuation w (combine m p) = m.coeff * w (key m) + valuation w p := by
  induction p with
  | nil =>
    by_cases hz : m.coeff = 0 <;> simp [combine, hz, valuation, Rat.zero_mul, Rat.add_zero]
  | cons a as ih =>
    by_cases e : m.tree = a.tree ∧ m.power = a.power
    · have he := key_eq e
      by_cases hz : m.coeff + a.coeff = 0
      · simp only [combine, if_pos e, if_pos hz, valuation, he]
        grind
      · simp only [combine, if_pos e, if_neg hz, valuation]
        change (m.coeff + a.coeff) * w (key m) + _ = _
        rw [he]
        grind
    · simp only [combine, if_neg e, valuation, ih]
      grind

theorem valuation_collect (w : Key → Rat) (p : TimePolynomial) :
    valuation w (collect p) = valuation w p := by
  induction p with
  | nil => rfl
  | cons m ms ih =>
    change valuation w (combine m (collect ms)) = m.coeff*w (key m) + valuation w ms
    rw [valuation_combine, ih]

theorem valuation_append (w : Key → Rat) (p q : TimePolynomial) :
    valuation w (p ++ q) = valuation w p + valuation w q := by
  induction p with
  | nil => simp [valuation, Rat.zero_add]
  | cons m ms ih =>
    simp only [List.cons_append, valuation, ih]
    grind

theorem valuation_scale (w : Key → Rat) (s : Rat) (p : TimePolynomial) :
    valuation w (scale s p) = s * valuation w p := by
  induction p with
  | nil => simp [scale, valuation]
  | cons m ms ih =>
    change ((s*m.coeff)*w (key m) + valuation w (scale s ms)) = s * (m.coeff*w (key m) + valuation w ms)
    rw [ih]
    grind

private theorem combine_preserves_avoid (q : Key) (m : Term) (p : TimePolynomial)
    (hm : key m ≠ q) (hp : ∀ x ∈ p, key x ≠ q) :
    ∀ x ∈ combine m p, key x ≠ q := by
  induction p with
  | nil =>
    intro x hx
    by_cases hz : m.coeff = 0
    · simp [combine, hz] at hx
    · have e : x = m := by simpa [combine, hz] using hx
      exact e ▸ hm
  | cons a as ih =>
    have ha := hp a (List.mem_cons_self ..)
    have hs (x : Term) (hx : x ∈ as) := hp x (List.mem_cons_of_mem _ hx)
    by_cases e : m.tree = a.tree ∧ m.power = a.power
    · by_cases hz : m.coeff + a.coeff = 0
      · simpa only [combine, if_pos e, if_pos hz] using hs
      · intro x hx
        simp only [combine, if_pos e, if_neg hz, List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact hm
        · exact hs x hx
    · intro x hx
      simp only [combine, if_neg e, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact ha
      · exact ih hs x hx

theorem normal_combine (m : Term) (p : TimePolynomial) (hp : normal p) :
    normal (combine m p) := by
  induction p with
  | nil =>
    by_cases hz : m.coeff = 0 <;> simp [combine, normal, hz]
  | cons a as ih =>
    obtain ⟨ha, hav, hn⟩ := hp
    by_cases e : m.tree = a.tree ∧ m.power = a.power
    · by_cases hz : m.coeff + a.coeff = 0
      · simpa only [combine, if_pos e, if_pos hz] using hn
      · simp only [combine, if_pos e, if_neg hz, normal]
        exact ⟨hz, fun x hx ↦ by change key x ≠ key m; rw [key_eq e]; exact hav x hx, hn⟩
    · simp only [combine, if_neg e, normal]
      exact ⟨ha, combine_preserves_avoid (key a) m as (key_ne e) hav, ih hn⟩

theorem normal_collect (p : TimePolynomial) : normal (collect p) := by
  induction p with
  | nil => trivial
  | cons a as ih => exact normal_combine a (collect as) ih

private theorem zero_weight_absent (q : Key) (p : TimePolynomial) (h : ∀ m ∈ p, key m ≠ q) :
    valuation (fun k ↦ if k = q then 1 else 0) p = 0 := by
  induction p with
  | nil => rfl
  | cons a as ih =>
    have ha := h a (List.mem_cons_self ..)
    have hs := ih (fun m hm ↦ h m (List.mem_cons_of_mem _ hm))
    simp only [valuation, if_neg ha, hs]
    grind

theorem normal_zero (p : TimePolynomial) (hn : normal p)
    (hz : ∀ w, valuation w p = 0) : p = [] := by
  cases p with
  | nil => rfl
  | cons a as =>
    obtain ⟨ha, hav, _⟩ := hn
    have h := hz (fun k ↦ if k = key a then 1 else 0)
    have hs := zero_weight_absent (key a) as hav
    simp only [valuation, hs] at h
    exfalso
    apply ha
    grind

theorem same_of_valuations (p q : TimePolynomial)
    (h : ∀ w, valuation w p = valuation w q) : same p q = true := by
  apply List.isEmpty_iff.mpr
  apply normal_zero _ (normal_collect _)
  intro w
  rw [valuation_collect, valuation_append, valuation_scale, h w]
  grind

end EuclideanMidpointRigidity.Jet.DirichletNormal

noncomputable section
namespace EuclideanMidpointRigidity.Jet.DirichletNormal
set_option maxHeartbeats 1000000

def dWeight (w : Key → Rat) (k : Key) : Rat := (k.2:Rat) * w (k.1,k.2-1)
def tWeight (w : Key → Rat) (s : Rat) (k : Key) : Rat := s^k.2 * w (k.1,0)
def iWeight (w : Key → Rat) (k : Key) : Rat :=
  (w (k.1,k.2+2)-w (k.1,(k.2+2)%2)) / ((((k.2+2:Nat):Rat))*(((k.2+2:Nat):Rat)-1))

theorem valuation_differentiate (w : Key → Rat) (p : TimePolynomial) :
    valuation w (differentiate p) = valuation (dWeight w) p := by
  induction p with
  | nil => rfl
  | cons m ms ih =>
    rcases m with ⟨t, n, c⟩
    cases n with
    | zero =>
      change valuation w (differentiate ms) = c*((0:Rat)*w (t,0)) + valuation (dWeight w) ms
      rw [ih]
      grind
    | succ n =>
      change (c*((n+1:Nat):Rat))*w (t,n) + valuation w (differentiate ms) =
        c*(((n+1:Nat):Rat)*w (t,n)) + valuation (dWeight w) ms
      rw [ih]
      grind

theorem valuation_atTime (w : Key → Rat) (p : TimePolynomial) (s : Rat) :
    valuation w (atTime p s) = valuation (tWeight w s) p := by
  unfold atTime
  rw [valuation_collect]
  induction p with
  | nil => rfl
  | cons m ms ih =>
    rcases m with ⟨t, n, c⟩
    change (c*s^n)*w (t,0) + _ = c*(s^n*w (t,0)) + valuation (tWeight w s) ms
    rw [← ih]
    grind

private theorem integrated_weight (c b x y rest : Rat) :
    (c/b)*x + ((-(c/b))*y + rest) = c*((x-y)/b)+rest := by
  simp only [Rat.div_def]
  grind

theorem valuation_dirichlet (w : Key → Rat) (p : TimePolynomial) :
    valuation w (dirichlet p) = valuation (iWeight w) p := by
  unfold dirichlet
  rw [valuation_collect]
  induction p with
  | nil => rfl
  | cons m ms ih =>
    rcases m with ⟨t, n, c⟩
    let b : Rat := ((n+2:Nat):Rat)*(((n+2:Nat):Rat)-1)
    change (c/b)*w (t,n+2) + ((-(c/b))*w (t,(n+2)%2) + _) =
      c*((w (t,n+2)-w (t,(n+2)%2))/b) + valuation (iWeight w) ms
    rw [← ih]
    exact integrated_weight c b (w (t,n+2)) (w (t,(n+2)%2)) _

end EuclideanMidpointRigidity.Jet.DirichletNormal

namespace EuclideanMidpointRigidity.Jet

/-- Every rational endpoint whose square is one evaluates powers by their parity. -/
theorem rat_endpoint_pow_mod_two (t : Rat) (hu : t*t=1) (k : Nat) :
    t^k = t^(k%2) := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    match k with
    | 0 => rfl
    | 1 => rfl
    | n+2 =>
      have h := ih n (by omega)
      calc
        t^(n+2) = t^n * (t*t) := by rw [Rat.pow_succ, Rat.pow_succ, Rat.mul_assoc]
        _ = t^n := by rw [hu, Rat.mul_one]
        _ = t^(n%2) := h
        _ = t^((n+2)%2) := by rw [show (n+2)%2 = n%2 by omega]

theorem dirichlet_monomial_endpoint (k : Nat) (a t : Rat) (ht : t=1 ∨ t= -1) :
    a*t^k + (-a)*t^(k%2) = 0 := by
  have hu : t*t=1 := by
    rcases ht with rfl|rfl
    · exact Rat.mul_one _
    · rw [Rat.neg_mul, Rat.one_mul, Rat.neg_neg]
  rw [rat_endpoint_pow_mod_two t hu k, Rat.neg_mul, Rat.add_neg_cancel]

/-- The implementation uses the rational subtraction in the denominator and natural
subtraction when differentiating a monomial. These agree at every input degree. -/
theorem dirichlet_monomial_coefficient (n : Nat) (c : Rat) :
    (c / ((↑(n+2) : Rat) * (↑(n+2) - 1))) * ↑(n+2) * ↑(n+1) = c := by
  have h1 : (↑(n+1) : Rat) ≠ 0 := fun e => (by omega : n+1 ≠ 0) (Rat.natCast_eq_zero_iff.mp e)
  have h2 : (↑(n+2) : Rat) ≠ 0 := fun e => (by omega : n+2 ≠ 0) (Rat.natCast_eq_zero_iff.mp e)
  have he : (↑(n+2) : Rat) - 1 = ↑(n+1) := by
    change (↑((n+1)+1) : Rat) - 1 = ↑(n+1)
    rw [Rat.natCast_add]
    exact Rat.add_sub_cancel
  rw [he, Rat.mul_assoc]
  apply Rat.div_mul_cancel
  exact fun h => (Rat.mul_eq_zero.mp h).elim h2 h1

theorem dirichlet_parity_correction_vanishes (k : Nat) (a : Rat) :
    a * (↑(k%2) : Rat) * (↑((k%2)-1) : Rat) = 0 := by
  have h : k%2 = 0 ∨ k%2 = 1 := by omega
  rcases h with e|e <;> rw [e] <;> simp


end EuclideanMidpointRigidity.Jet

namespace EuclideanMidpointRigidity.Jet.DirichletScalar

variable {T : Type u}
abbrev D (w : T × Nat → Rat) (k : T × Nat) : Rat := (k.2:Rat) * w (k.1,k.2-1)
abbrev E (w : T × Nat → Rat) (s : Rat) (k : T × Nat) : Rat := s^k.2 * w (k.1,0)
abbrev I (w : T × Nat → Rat) (k : T × Nat) : Rat :=
  (w (k.1,k.2+2)-w (k.1,(k.2+2)%2)) / (((k.2+2:Nat):Rat)*(((k.2+2:Nat):Rat)-1))

theorem inverse_second_derivative (w : T × Nat → Rat) (k : T × Nat) :
    I (D (D w)) k = w k := by
  obtain ⟨t,n⟩ := k
  have low : D (D w) (t,(n+2)%2) = 0 := by
    have hp : (n+2)%2=0 ∨ (n+2)%2=1 := by omega
    rcases hp with h|h <;> rw [h] <;> simp [D]
  have high : D (D w) (t,n+2) = w (t,n) * ((↑(n+2):Rat) * (↑(n+2)-1)) := by
    change (↑(n+2):Rat) * ((↑(n+1):Rat) * w (t,n)) = _
    have he : (↑(n+2):Rat)-1 = ↑(n+1) := by
      change (↑((n+1)+1):Rat)-1 = ↑(n+1)
      rw [Rat.natCast_add]
      exact Rat.add_sub_cancel
    rw [he, Rat.mul_comm (w (t,n)), Rat.mul_assoc]
  have nz1 : (↑(n+2):Rat) ≠ 0 := fun e => (by omega : n+2≠0) (Rat.natCast_eq_zero_iff.mp e)
  have nz2 : (↑(n+2):Rat)-1 ≠ 0 := by
    change (↑((n+1)+1):Rat)-1 ≠ 0
    rw [Rat.natCast_add]
    change (↑(n+1):Rat) + 1 - 1 ≠ 0
    rw [Rat.add_sub_cancel]
    exact fun e => (by omega : n+1≠0) (Rat.natCast_eq_zero_iff.mp e)
  change (D (D w) (t,n+2)-D (D w) (t,(n+2)%2)) / _ = _
  rw [high, low, Rat.sub_eq_add_neg, Rat.neg_zero, Rat.add_zero]
  exact Rat.mul_div_cancel (fun h => (Rat.mul_eq_zero.mp h).elim nz1 nz2)

theorem inverse_endpoint (w : T × Nat → Rat) (s : Rat) (hs : s=1 ∨ s = -1) (k : T × Nat) :
    I (E w s) k = 0 := by
  have hu : s*s=1 := by
    rcases hs with rfl|rfl
    · exact Rat.mul_one _
    · rw [Rat.neg_mul, Rat.one_mul, Rat.neg_neg]
  change (s^(k.2+2)*w (k.1,0)-s^((k.2+2)%2)*w (k.1,0)) / _ = 0
  rw [rat_endpoint_pow_mod_two s hu (k.2+2), Rat.sub_self, Rat.div_def, Rat.zero_mul]

end EuclideanMidpointRigidity.Jet.DirichletScalar

noncomputable section
namespace EuclideanMidpointRigidity.Jet.DirichletNormal

def checkPair (p f : TimePolynomial) : Bool :=
  same (differentiate (differentiate p)) f && same (atTime p (-1)) [] && same (atTime p 1) []

def checkAt (σ : Rat) (ps : List TimePolynomial) (n : Nat) : Bool :=
  checkPair ((ps[n]?).getD []) (forcing σ ps n)

theorem check_appended_coefficient (σ : Rat) (initial later : List TimePolynomial)
    (allIntegrals : ∀ f, checkPair (dirichlet f) f = true) :
    let p := dirichlet (forcing σ initial initial.length)
    checkAt σ (initial ++ p :: later) initial.length = true := by
  let p := dirichlet (forcing σ initial initial.length)
  change checkPair (((initial ++ p::later)[initial.length]?).getD [])
    (forcing σ (initial ++ p::later) initial.length) = true
  have hi : (((initial ++ p :: later)[initial.length]?).getD []) = p := by
    simp
  rw [hi, forcing_on_prefix σ initial (p::later) initial.length (Nat.le_refl _)]
  exact allIntegrals (forcing σ initial initial.length)

theorem signed_boundaries_of_dirichlet (σ : Rat)
    (allIntegrals : ∀ f, checkPair (dirichlet f) f = true) : boundaryEquations σ = true := by
  let p0 : TimePolynomial := []
  let p1 : TimePolynomial := [⟨.direction,1,1⟩]
  let p2 := dirichlet (forcing σ [p0,p1] 2)
  let p3 := dirichlet (forcing σ [p0,p1,p2] 3)
  let p4 := dirichlet (forcing σ [p0,p1,p2,p3] 4)
  let p5 := dirichlet (forcing σ [p0,p1,p2,p3,p4] 5)
  let p6 := dirichlet (forcing σ [p0,p1,p2,p3,p4,p5] 6)
  let ps := [p0,p1,p2,p3,p4,p5,p6]
  have hshape : signedPaths σ = ps := rfl
  change [2,3,4,5,6].all (checkAt σ (signedPaths σ)) = true
  rw [hshape]
  have h2 : checkAt σ ps 2 = true := check_appended_coefficient σ [p0,p1] [p3,p4,p5,p6] allIntegrals
  have h3 : checkAt σ ps 3 = true := check_appended_coefficient σ [p0,p1,p2] [p4,p5,p6] allIntegrals
  have h4 : checkAt σ ps 4 = true := check_appended_coefficient σ [p0,p1,p2,p3] [p5,p6] allIntegrals
  have h5 : checkAt σ ps 5 = true := check_appended_coefficient σ [p0,p1,p2,p3,p4] [p6] allIntegrals
  have h6 : checkAt σ ps 6 = true := check_appended_coefficient σ [p0,p1,p2,p3,p4,p5] [] allIntegrals
  simp only [List.all_cons, List.all_nil, h2, h3, h4, h5, h6, Bool.and_self]

end EuclideanMidpointRigidity.Jet.DirichletNormal

noncomputable section
namespace EuclideanMidpointRigidity.Jet.DirichletNormal

theorem valuation_zero_weight (p : TimePolynomial) : valuation (fun _ ↦ 0) p = 0 := by
  induction p with
  | nil => rfl
  | cons m ms ih =>
    change m.coeff*0 + valuation (fun _ ↦ 0) ms = 0
    rw [ih, Rat.mul_zero, Rat.zero_add]

theorem integrated_second (derivativeInverse : ∀ w k, iWeight (dWeight (dWeight w)) k = w k)
    (p : TimePolynomial) : same (differentiate (differentiate (dirichlet p))) p = true := by
  apply same_of_valuations
  intro w
  rw [valuation_differentiate, valuation_differentiate, valuation_dirichlet]
  exact congrArg (fun g ↦ valuation g p) (funext (derivativeInverse w))

theorem integrated_endpoint (endpointInverse : ∀ w s, s=1 ∨ s= -1 → ∀ k, iWeight (tWeight w s) k = 0)
    (p : TimePolynomial) (s : Rat) (hs : s=1 ∨ s= -1) : same (atTime (dirichlet p) s) [] = true := by
  apply same_of_valuations
  intro w
  rw [valuation_atTime, valuation_dirichlet]
  change valuation (iWeight (tWeight w s)) p = 0
  rw [show iWeight (tWeight w s) = fun _ ↦ 0 from funext (endpointInverse w s hs)]
  exact valuation_zero_weight p

theorem integrated_check (derivativeInverse : ∀ w k, iWeight (dWeight (dWeight w)) k = w k)
    (endpointInverse : ∀ w s, s=1 ∨ s= -1 → ∀ k, iWeight (tWeight w s) k = 0)
    (p : TimePolynomial) : checkPair (dirichlet p) p = true := by
  unfold checkPair
  rw [integrated_second derivativeInverse, integrated_endpoint endpointInverse p (-1) (Or.inr rfl),
    integrated_endpoint endpointInverse p 1 (Or.inl rfl)]
  rfl

end EuclideanMidpointRigidity.Jet.DirichletNormal

noncomputable section
namespace EuclideanMidpointRigidity.Jet.DirichletNormal

theorem dirichlet_second_exact (f : TimePolynomial) :
    same (differentiate (differentiate (dirichlet f))) f = true :=
  integrated_second (fun w k ↦ DirichletScalar.inverse_second_derivative w k) f

theorem dirichlet_endpoint_exact (f : TimePolynomial) (s : Rat) (hs : s=1 ∨ s= -1) :
    same (atTime (dirichlet f) s) [] = true :=
  integrated_endpoint (fun w t ht k ↦ DirichletScalar.inverse_endpoint w t ht k) f s hs

theorem dirichlet_checks_all (f : TimePolynomial) : checkPair (dirichlet f) f = true :=
  integrated_check (fun w k ↦ DirichletScalar.inverse_second_derivative w k)
    (fun w t ht k ↦ DirichletScalar.inverse_endpoint w t ht k) f

theorem boundaryEquations_all (σ : Rat) : boundaryEquations σ = true :=
  signed_boundaries_of_dirichlet σ dirichlet_checks_all

end EuclideanMidpointRigidity.Jet.DirichletNormal
