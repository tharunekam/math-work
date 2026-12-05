import Std

namespace Ramsey552.CutIncidence

/-- Sum over a finite prefix of the natural numbers. -/
def total : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n+1, f => total n f + f n

private theorem mono (n : Nat) (f g : Nat → Int)
    (h : ∀ i < n, f i ≤ g i) : total n f ≤ total n g := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    simp only [total]
    have h0 := ih (fun i hi => h i (by omega))
    have h1 := h n (by omega)
    omega

private theorem add (n : Nat) (f g : Nat → Int) :
    total n (fun i => f i + g i) = total n f + total n g := by
  induction n with
  | zero => simp [total]
  | succ n ih => simp only [total, ih]; omega

private theorem const (n : Nat) (a : Int) : total n (fun _ => a) = n*a := by
  induction n with
  | zero => simp [total]
  | succ n ih => simp [total, ih, Int.add_mul]

private theorem scale (n : Nat) (a : Int) (g : Nat → Int) :
    total n (fun i => a*g i) = a*total n g := by
  induction n with
  | zero => simp [total]
  | succ n ih => simp [total, ih, Int.mul_add]

private theorem swap (n m : Nat) (f : Nat → Nat → Int) :
    total n (fun i => total m (f i)) = total m (fun j => total n (fun i => f i j)) := by
  induction n with
  | zero => simp only [total]; rw [const]; simp
  | succ n ih =>
    simp only [total]
    rw [add, ← ih]

private theorem congr (n : Nat) (f g : Nat → Int) (h : ∀ i < n, f i = g i) :
    total n f = total n g :=
  Int.le_antisymm (mono n f g (by intro i hi; have := h i hi; omega))
                  (mono n g f (by intro i hi; have := h i hi; omega))

def bit (p : Bool) : Int := if p then 1 else 0

private theorem atMostOne (n : Nat) (p : Nat → Bool)
    (h : ∀ i j, i < j → j < n → p i = true → p j = true → False) :
    total n (fun i => bit (p i)) ≤ 1 := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    cases hn : p n with
    | false =>
      simpa [total, hn, bit] using ih (fun i j hij hj => h i j hij (by omega))
    | true =>
      have he : total n (fun i => bit (p i)) = 0 := by
        rw [congr n _ (fun _ => 0) (by
          intro i hi
          cases hp : p i with
          | false => simp [bit]
          | true => exact False.elim (h i n hi (by omega) hp hn)), const]
        simp
      rw [total, he, hn]; decide

/-- Distinct rows and distinct columns cannot span four edges. -/
def RectangleFree (t s : Nat) (B : Nat → Nat → Bool) : Prop :=
  ∀ i j, i < j → j < t → ∀ u v, u < v → v < s →
    B i u = true → B i v = true → B j u = true → B j v = true → False

private theorem rowPairs (t s : Nat) (B : Nat → Nat → Bool) (h : RectangleFree t s B)
    {i j : Nat} (hij : i < j) (hj : j < t) :
    total s (fun u => bit (B i u) * bit (B j u)) ≤ 1 := by
  have same : (fun u => bit (B i u) * bit (B j u)) =
      (fun u => bit (B i u && B j u)) := by
    funext u
    cases B i u <;> cases B j u <;> decide
  rw [same]
  apply atMostOne
  intro u v huv hv hu hv'
  simp only [Bool.and_eq_true] at hu hv'
  exact h i j hij hj u v huv hv hu.1 hv'.1 hu.2 hv'.2

/-- Column degree into a chosen row set. -/
def col (t : Nat) (B : Nat → Nat → Bool) (v : Nat) :=
  total t (fun i => bit (B i v))

/-- Sum of the counts of ordered pairs of distinct row neighbors. -/
theorem secondMoment (t s : Nat) (B : Nat → Nat → Bool) (h : RectangleFree t s B) :
    total s (fun v => col t B v * (col t B v-1)) ≤ (t:Int)*(t-1) := by
  induction t with
  | zero => simp [col,total,const]
  | succ t ih =>
    have ht : RectangleFree t s B := by
      intro i j hij hj
      exact h i j hij (by omega)
    have old := ih ht
    have inc : total s (fun v => bit (B t v)*col t B v) ≤ t := by
      unfold col
      simp only [← scale]
      rw [swap]
      have upper := mono t (fun i => total s (fun v => bit (B t v)*bit (B i v)))
        (fun _ => 1) (by
          intro i hi
          simpa only [Int.mul_comm] using rowPairs (t+1) s B h hi (by omega : t < t+1))
      simpa only [const, Int.mul_one] using upper
    have step (v : Nat) : col (t+1) B v * (col (t+1) B v-1) =
        col t B v * (col t B v-1) + 2*(bit (B t v)*col t B v) := by
      change (col t B v + bit (B t v)) * (col t B v + bit (B t v) - 1) = _
      cases B t v <;> simp [bit] <;> grind
    rw [congr s _ _ (fun v _ => step v), add, scale]
    simp only [Int.natCast_succ]
    grind

private theorem nonnegSq (v : Int) : 0 ≤ v*v := by
  by_cases hv : 0 ≤ v
  · exact Int.mul_nonneg hv hv
  · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)

private theorem cauchy (s : Nat) (f : Nat → Int) :
    total s f * total s f ≤ (s:Int)*total s (fun v => f v*f v) := by
  have pair (a : Int) :
      0 ≤ (s:Int)*(a*a) + total s (fun v => f v*f v) + (-2*a)*total s f := by
    have p := mono s (fun _ => 0)
      (fun v => a*a + f v*f v + (-2*a)*f v) (by
        intro v _
        have q := nonnegSq (a-f v)
        grind)
    simpa only [add, const, scale, Int.mul_zero] using p
  have allPairs := mono s (fun _ => 0)
    (fun i => (s:Int)*(f i*f i) + total s (fun v => f v*f v) + (-2*f i)*total s f)
    (fun i _ => pair (f i))
  have clean : (fun i => (-2*f i)*total s f) = (fun i => (-2*total s f)*f i) := by
    funext i; grind
  simp only [add, const, scale, clean, Int.mul_zero] at allPairs
  grind

/-- If a rectangular incidence matrix has no rectangle with four 1s, its
edge count e and its side sizes s,t satisfy e² ≤ s(e+t(t−1)). -/
theorem edgeQuadratic (t s : Nat) (B : Nat → Nat → Bool) (h : RectangleFree t s B) :
    let e := total s (col t B)
    e*e ≤ (s:Int)*(e+(t:Int)*(t-1)) := by
  dsimp only
  have moment := secondMoment t s B h
  have sq := cauchy s (col t B)
  have split : (fun v => col t B v * col t B v) =
      fun v => col t B v + col t B v * (col t B v-1) := by
    funext v; grind
  rw [split, add] at sq
  have compare := Int.mul_nonneg (show 0 ≤ (s:Int) by omega)
    (show 0 ≤ (t:Int)*(t-1) - total s (fun v => col t B v * (col t B v-1)) by omega)
  grind

/-- The neighborhood union of t vertices, each with at least d neighbors,
has size s with s(d+t−1) ≥ d²t. Rectangle-free incidence is the only
intersection hypothesis. The side s can be the union of all neighbors. -/
theorem neighborhoodExpansion (t s : Nat) (d : Int) (ht : 0 < t) (hd : 0 ≤ d)
    (B : Nat → Nat → Bool) (h : RectangleFree t s B)
    (rows : ∀ i < t, d ≤ total s (fun v => bit (B i v))) :
    d*d*(t:Int) ≤ (s:Int)*(d+(t:Int)-1) := by
  let e := total s (col t B)
  have low : d*(t:Int) ≤ e := by
    have lo := mono t (fun _ => d) (fun i => total s (fun v => bit (B i v))) rows
    rw [const, swap] at lo
    change d*(t:Int) ≤ total s (fun j => total t (fun i => bit (B i j)))
    rw [Int.mul_comm d (t:Int)]; exact lo
  have square : e*e ≤ (s:Int)*(e+(t:Int)*(t-1)) := edgeQuadratic t s B h
  have st : 0 ≤ (s:Int) := by omega
  have tt : 1 ≤ (t:Int) := by omega
  by_cases small : (s:Int) ≤ d*(t:Int)
  · have p := Int.mul_nonneg (show 0 ≤ e-d*(t:Int) by omega)
      (show 0 ≤ e+d*(t:Int)-(s:Int) by
        have := Int.mul_nonneg hd (show 0 ≤ (t:Int) by omega)
        omega)
    by_cases ok : d*d*(t:Int) ≤ (s:Int)*(d+(t:Int)-1)
    · exact ok
    · have bad := Int.mul_nonneg
        (show 0 ≤ d*d*(t:Int)-(s:Int)*(d+(t:Int)-1)-1 by omega)
        (show 0 ≤ (t:Int) by omega)
      grind
  · have p := Int.mul_nonneg hd (show 0 ≤ (s:Int)-d*(t:Int) by omega)
    have pp := Int.mul_nonneg st (show 0 ≤ (t:Int)-1 by omega)
    grind

/-- A simple undirected finite-vertex presentation with four-cycle subgraph
exclusion. The carrier may be any type; only the enumerated sides below
need to be finite. Extra edges between the four vertices are allowed. -/
structure QuadrilateralFreeGraph (V : Type) where
  adjacent : V → V → Bool
  loopless : ∀ v, adjacent v v = false
  symmetric : ∀ x y, adjacent x y = adjacent y x
  noFour : ∀ w x y z, w ≠ x → w ≠ y → w ≠ z → x ≠ y → x ≠ z → y ≠ z →
    adjacent w x = true → adjacent x y = true →
    adjacent y z = true → adjacent z w = true → False

/-- Restrict the adjacency relation to any two indexed vertex sets. These
sets may overlap. Looplessness supplies all cross-side inequalities. -/
theorem graphRectangleFree {V : Type} (G : QuadrilateralFreeGraph V)
    (t s : Nat) (row column : Nat → V)
    (rowDistinct : ∀ i j, i < j → j < t → row i ≠ row j)
    (colDistinct : ∀ u v, u < v → v < s → column u ≠ column v) :
    RectangleFree t s (fun i u => G.adjacent (row i) (column u)) := by
  intro i j hij hj u v huv hv aiu aiv aju ajv
  have distinct {x y} (hxy : G.adjacent x y = true) : x ≠ y := by
    intro eq
    subst y
    rw [G.loopless] at hxy
    contradiction
  apply G.noFour (row i) (column u) (row j) (column v)
    (distinct aiu) (rowDistinct i j hij hj) (distinct aiv)
    (fun e => distinct aju e.symm) (colDistinct u v huv hv) (distinct ajv)
    aiu _ ajv _
  · rw [G.symmetric]; exact aju
  · rw [G.symmetric]; exact aiv

/-- The cut bound for the adjacency of an actual graph, requiring only the
four-distinct-vertices subgraph exclusion and an injective enumeration of
each side of the cut. -/
theorem graphCutBound {V : Type} (G : QuadrilateralFreeGraph V)
    (t s : Nat) (row column : Nat → V)
    (hr : ∀ i j, i < j → j < t → row i ≠ row j)
    (hc : ∀ u v, u < v → v < s → column u ≠ column v) :
    let e := total s (col t (fun i u => G.adjacent (row i) (column u)))
    e*e ≤ (s:Int)*(e+(t:Int)*(t-1)) :=
  edgeQuadratic t s _ (graphRectangleFree G t s row column hr hc)

/-- The expansion estimate for the same loopless graph: when each listed
row has at least d neighbors among the listed columns, s(d+t−1) ≥ d²t. -/
theorem graphExpansion {V : Type} (G : QuadrilateralFreeGraph V)
    (t s : Nat) (d : Int) (ht : 0 < t) (hd : 0 ≤ d)
    (row column : Nat → V)
    (hr : ∀ i j, i < j → j < t → row i ≠ row j)
    (hc : ∀ u v, u < v → v < s → column u ≠ column v)
    (degrees : ∀ i < t, d ≤ total s (fun u => bit (G.adjacent (row i) (column u)))) :
    d*d*(t:Int) ≤ (s:Int)*(d+(t:Int)-1) :=
  neighborhoodExpansion t s d ht hd _ (graphRectangleFree G t s row column hr hc) degrees

#print axioms graphExpansion
#print axioms graphCutBound
#print axioms graphRectangleFree
#print axioms neighborhoodExpansion
#print axioms edgeQuadratic
#print axioms secondMoment

end Ramsey552.CutIncidence
