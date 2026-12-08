import Init

namespace SquareAdditiveSearch.Multiplicative

/-- For one rational edge, the two factors of its denominator and of its gap. -/
structure Edge where
  a : Nat
  b : Nat
  g : Nat
  h : Nat
  aPos : 0 < a
  bPos : 0 < b
  gPos : 0 < g
  hPos : 0 < h

def Edge.den (e : Edge) : Nat := e.a * e.b
def Edge.plus (e : Edge) : Nat := e.a ^ 2 * e.g
def Edge.minus (e : Edge) : Nat := e.b ^ 2 * e.h
def Edge.gap (e : Edge) : Nat := e.g * e.h

private theorem coprimeTransfer {a r s q : Nat} (aq : a ∣ q) (as' : a ∣ s)
    (unit : q.Coprime (s.gcd r)) : a.Coprime r := by
  have da := Nat.gcd_dvd_left a r
  have dr := Nat.gcd_dvd_right a r
  have d := Nat.dvd_gcd (Nat.dvd_trans da aq) (Nat.dvd_gcd (Nat.dvd_trans da as') dr)
  change q.gcd (s.gcd r) = 1 at unit
  rw [unit] at d
  exact Nat.dvd_one.mp d

/-- The common factor condition follows from the separation of the two edge
numerators. The separation is twice the lower root for an odd denominator,
and the lower root after halving the numerators of an even denominator. -/
theorem coprimeFromSeparation {q r s anchor : Nat} (unit : q.Coprime anchor)
    (sep : s = r + anchor) : q.Coprime (s.gcd r) := by
  have ds := Nat.gcd_dvd_left s r
  have dr := Nat.gcd_dvd_right s r
  have dsum : s.gcd r ∣ r + anchor := sep ▸ ds
  have da : s.gcd r ∣ anchor := (Nat.dvd_add_iff_right dr).mpr dsum
  have common := Nat.dvd_gcd (Nat.gcd_dvd_left q (s.gcd r))
    (Nat.dvd_trans (Nat.gcd_dvd_right q (s.gcd r)) da)
  change q.gcd anchor = 1 at unit
  rw [unit] at common
  exact Nat.dvd_one.mp common

/-- Splits the entire square of the denominator between the two factors; no
factorization into prime powers or bound on the number of primes is required. -/
theorem splitSquaredFactors {q gap r s : Nat} (hq : 0 < q) (hv : 0 < gap)
    (factor : s * r = q ^ 2 * gap) (unit : q.Coprime (s.gcd r)) :
    ∃ e : Edge, e.den = q ∧ e.plus = s ∧ e.minus = r ∧ e.gap = gap ∧
      e.a.Coprime e.b := by
  have q2 : q ^ 2 ∣ s * r := ⟨gap, factor⟩
  have qd : q ∣ s * r := Nat.dvd_trans (by rw [Nat.pow_two]; exact Nat.dvd_mul_right _ _) q2
  obtain ⟨a, b, as', br, ab⟩ := Nat.dvd_mul.mp qd
  have aq : a ∣ q := ⟨b, ab.symm⟩
  have bq : b ∣ q := ⟨a, by rw [← ab, Nat.mul_comm]⟩
  have ar := coprimeTransfer aq as' unit
  have bs := coprimeTransfer bq br (by rwa [Nat.gcd_comm r s])
  have abco : a.Coprime b := by
    have d := Nat.dvd_gcd (Nat.gcd_dvd_left a b) (Nat.dvd_trans (Nat.gcd_dvd_right a b) br)
    change a.gcd r = 1 at ar
    rw [ar] at d
    exact Nat.dvd_one.mp d
  have a2 : a ^ 2 ∣ q ^ 2 := (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mpr aq
  have b2 : b ^ 2 ∣ q ^ 2 := (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mpr bq
  obtain ⟨g, sg⟩ := (ar.pow_left 2).dvd_of_dvd_mul_right (Nat.dvd_trans a2 q2)
  obtain ⟨h, rh⟩ := (bs.pow_left 2).dvd_of_dvd_mul_left (Nat.dvd_trans b2 q2)
  have whole : q ^ 2 * (g * h) = q ^ 2 * gap := by
    calc
      q ^ 2 * (g * h) = (a ^ 2 * g) * (b ^ 2 * h) := by rw [← ab, Nat.mul_pow]; ac_rfl
      _ = s * r := by rw [← sg, ← rh]
      _ = q ^ 2 * gap := factor
  have gh := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos hq) whole
  have pab : 0 < a * b := ab.symm ▸ hq
  have pgh : 0 < g * h := gh.symm ▸ hv
  exact ⟨⟨a,b,g,h,Nat.pos_of_mul_pos_right pab,Nat.pos_of_mul_pos_left pab,
    Nat.pos_of_mul_pos_right pgh,Nat.pos_of_mul_pos_left pgh⟩, ab, sg.symm, rh.symm, gh, abco⟩


/-- Raw cleared roots above an anchor give an edge for odd denominators.
Coprimality with twice the anchor is precisely what the proof uses. -/
theorem splitRootEdge {q gap u v : Nat} (hq : 0 < q) (hv : 0 < gap) (order : u ≤ v)
    (unit : q.Coprime (2*u)) (squares : v^2 = u^2 + q^2*gap) :
    ∃ e : Edge, e.den = q ∧ e.plus = v+u ∧ e.minus = v-u ∧ e.gap = gap ∧ e.a.Coprime e.b := by
  apply splitSquaredFactors hq hv
  · have diff : v = u+(v-u) := by omega
    generalize v-u = z at *
    rw [diff] at squares ⊢
    grind
  · exact coprimeFromSeparation unit (by omega)

/-- For an even denominator 2q and odd cleared roots, divide both numerators
by two. Their normalized sum and difference have separation exactly u. -/
theorem splitHalvedRootEdge {q gap u v : Nat} (hq : 0 < q) (hv : 0 < gap) (order : u ≤ v)
    (parity : v % 2 = u % 2) (unit : q.Coprime u) (squares : v^2 = u^2 + (2*q)^2*gap) :
    ∃ e : Edge, e.den = q ∧ e.plus = (v+u)/2 ∧ e.minus = (v-u)/2 ∧ e.gap = gap ∧ e.a.Coprime e.b := by
  have r2 : 2*((v-u)/2) = v-u := by omega
  have s2 : 2*((v+u)/2) = v+u := by omega
  have vs : v = (v+u)/2 + (v-u)/2 := by omega
  have us : (v+u)/2 = u + (v-u)/2 := by omega
  apply splitSquaredFactors hq hv
  · generalize (v-u)/2 = r at *
    generalize (v+u)/2 = s at *
    rw [vs, us] at squares
    rw [us]
    grind
  · exact coprimeFromSeparation unit (by omega)

def prod (f : Edge → Nat) (xs : List Edge) : Nat := (xs.map f).prod

private theorem prodMul (f g : Edge → Nat) (xs : List Edge) :
    prod (fun e => f e * g e) xs = prod f xs * prod g xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change (f x * g x) * prod _ xs = (f x * prod f xs) * (g x * prod g xs)
    rw [ih]
    ac_rfl

private theorem prodPlus (xs : List Edge) :
    prod Edge.plus xs = prod Edge.a xs ^ 2 * prod Edge.g xs := by
  induction xs with
  | nil => rfl
  | cons e xs ih =>
    change (e.a ^ 2 * e.g) * prod Edge.plus xs = (e.a * prod Edge.a xs) ^ 2 * (e.g * prod Edge.g xs)
    rw [ih, Nat.mul_pow]
    ac_rfl

private theorem prodPos (f : Edge → Nat) (h : ∀ e, 0 < f e) (xs : List Edge) :
    0 < prod f xs := by
  induction xs with
  | nil => exact Nat.one_pos
  | cons e xs ih => exact Nat.mul_pos (h e) ih

/-- A list records positive powers by repetition; a second list records
negative powers. If their denominator factors balance, the product is the
ratio of two positive divisors of the respective products of the gaps. -/
theorem balancedProduct (pos neg : List Edge)
    (balance : prod Edge.a pos * prod Edge.b neg = prod Edge.b pos * prod Edge.a neg) :
    ∃ n d : Nat, 0 < n ∧ 0 < d ∧ n ∣ prod Edge.gap pos ∧ d ∣ prod Edge.gap neg ∧
      (prod Edge.plus pos * prod Edge.den neg) * d =
        (prod Edge.den pos * prod Edge.plus neg) * n := by
  refine ⟨prod Edge.g pos, prod Edge.g neg, prodPos _ Edge.gPos _, prodPos _ Edge.gPos _, ?_, ?_, ?_⟩
  · exact ⟨prod Edge.h pos, prodMul Edge.g Edge.h pos⟩
  · exact ⟨prod Edge.h neg, prodMul Edge.g Edge.h neg⟩
  · rw [prodPlus, prodPlus, show prod Edge.den neg = _ from prodMul Edge.a Edge.b neg,
      show prod Edge.den pos = _ from prodMul Edge.a Edge.b pos, Nat.pow_two, Nat.pow_two]
    calc
      _ = (prod Edge.a pos * prod Edge.a neg * prod Edge.g pos * prod Edge.g neg) *
          (prod Edge.a pos * prod Edge.b neg) := by ac_rfl
      _ = _ := by rw [balance]; ac_rfl

/-- In particular the reduced numerator and denominator divide any such
positive witnesses to the same ratio. -/
theorem reducedRatioDivides {n d N D : Nat} (unit : n.Coprime d) (same : n * D = d * N) :
    n ∣ N ∧ d ∣ D := by
  exact ⟨unit.dvd_of_dvd_mul_left ⟨D, same.symm⟩,
    unit.symm.dvd_of_dvd_mul_left ⟨N, same⟩⟩


/-- A supplied reduced fraction representing the balanced edge product has
its numerator and denominator bounded separately by divisibility. -/
theorem balancedReducedDivides (pos neg : List Edge) {n d : Nat} (co : n.Coprime d)
    (balance : prod Edge.a pos * prod Edge.b neg = prod Edge.b pos * prod Edge.a neg)
    (rep : (prod Edge.plus pos * prod Edge.den neg) * d =
        (prod Edge.den pos * prod Edge.plus neg) * n) :
    n ∣ prod Edge.gap pos ∧ d ∣ prod Edge.gap neg := by
  obtain ⟨N,D,_,_,hdN,hdD,eq⟩ := balancedProduct pos neg balance
  let P := prod Edge.plus pos * prod Edge.den neg
  let Q := prod Edge.den pos * prod Edge.plus neg
  change P * D = Q * N at eq
  change P * d = Q * n at rep
  have positive : 0 < Q := Nat.mul_pos (prodPos _ (fun e => Nat.mul_pos e.aPos e.bPos) pos)
    (prodPos _ (fun e => Nat.mul_pos (Nat.pow_pos e.aPos) e.gPos) neg)
  have same : Q * (n * D) = Q * (d * N) := by
    calc
      _ = (Q * n) * D := by ac_rfl
      _ = (P * D) * d := by rw [← rep]; ac_rfl
      _ = _ := by rw [eq]; ac_rfl
  have ⟨h1,h2⟩ := reducedRatioDivides co (Nat.eq_of_mul_eq_mul_left positive same)
  exact ⟨Nat.dvd_trans h1 hdN, Nat.dvd_trans h2 hdD⟩

end SquareAdditiveSearch.Multiplicative

#print axioms SquareAdditiveSearch.Multiplicative.splitSquaredFactors
#print axioms SquareAdditiveSearch.Multiplicative.coprimeFromSeparation
#print axioms SquareAdditiveSearch.Multiplicative.balancedProduct
#print axioms SquareAdditiveSearch.Multiplicative.reducedRatioDivides

#print axioms SquareAdditiveSearch.Multiplicative.splitRootEdge
#print axioms SquareAdditiveSearch.Multiplicative.splitHalvedRootEdge
#print axioms SquareAdditiveSearch.Multiplicative.balancedReducedDivides
