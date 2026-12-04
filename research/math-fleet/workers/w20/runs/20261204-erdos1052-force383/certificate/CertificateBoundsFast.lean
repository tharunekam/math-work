import Mathlib

/- UNCOMPILED ALTERNATIVE. Requires CertificateCore, CertificateEngine and
CertificateBounds earlier in the compilation unit. Existing sources are unchanged.
All code is ordinary functional Lean. The fast validator implies the original
potentialChecks predicate, so its mathematical soundness interface is preserved. -/

namespace FleetCertificate

/-- Proposed prime tokens consumed by d. Correctness of their product is checked
by the validator; membership in the original token list is proved once below. -/
def costTokens : ℕ → List ℕ → List ℕ
  | _, [] => []
  | d, p :: ps =>
      if 1 < p ∧ d % p = 0 then p :: costTokens (d / p) ps
      else costTokens d ps

theorem costTokens_mem (d : ℕ) (ps : List ℕ) {q : ℕ}
    (member : q ∈ costTokens d ps) : q ∈ ps := by
  induction ps generalizing d with
  | nil => simpa only [costTokens] using member
  | cons p ps ih =>
      by_cases hit : 1 < p ∧ d % p = 0
      · have cases : q = p ∨ q ∈ costTokens (d / p) ps := by
          simpa only [costTokens, if_pos hit, List.mem_cons] using member
        rcases cases with rfl | tail
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem p (ih (d / p) tail)
      · have tail : q ∈ costTokens d ps := by
          simpa only [costTokens, if_neg hit] using member
        exact List.mem_cons_of_mem p (ih d tail)

/-- Repeated subproducts are harmless and avoid a quadratic deduplication pass. -/
def subdivisorList (ps : List ℕ) (e : ℕ) : List ℕ := divisorList (costTokens e ps)

theorem subdivisorList_complete (ps : List ℕ) (e : ℕ)
    (primes : ∀ p ∈ ps, p.Prime)
    (product : (costTokens e ps).prod = e) {d : ℕ} (divisor : d ∣ e) :
    d ∈ subdivisorList ps e := by
  have selected_prime : ∀ p ∈ costTokens e ps, p.Prime := by
    intro p hp
    exact primes p (costTokens_mem e ps hp)
  have selected_divisor : d ∣ (costTokens e ps).prod := by
    simpa only [product] using divisor
  exact divisorList_complete (costTokens e ps) selected_prime selected_divisor

private theorem list_all_true_of_forall {α : Type*} (f : α → Bool) (xs : List α)
    (h : ∀ x ∈ xs, f x = true) : xs.all f = true := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      have head : f x = true := h x List.mem_cons_self
      have tail : xs.all f = true :=
        ih (fun y hy => h y (List.mem_cons_of_mem x hy))
      simp only [List.all_cons, head, tail] <;> rfl

/-- Validate only genuine sub-divisor transitions. A wrong extraction product
causes rejection before any shorter transition list can be trusted. -/
def potentialChecksFast (ps ds : List ℕ) (C B : ℕ → ℕ) : Bool :=
  ds.all (fun e =>
    decide ((costTokens e ps).prod = e) &&
      (decide (scale ≤ B e) &&
        (subdivisorList ps e).all (fun d =>
          decide (1 < d → C d * B (e / d) ≤ scale * B e))))

theorem potentialChecksFast_implies (ps ds : List ℕ) (C B : ℕ → ℕ)
    (primes : ∀ p ∈ ps, p.Prime)
    (h : potentialChecksFast ps ds C B = true) : potentialChecks ds C B = true := by
  unfold potentialChecks
  apply list_all_true_of_forall
  intro e he
  have row := all_true_of_mem _ _ h he
  have parts : decide ((costTokens e ps).prod = e) = true ∧
      (decide (scale ≤ B e) = true ∧
        (subdivisorList ps e).all (fun d =>
          decide (1 < d → C d * B (e / d) ≤ scale * B e)) = true) := by
    simpa only [Bool.and_eq_true] using row
  have product : (costTokens e ps).prod = e := of_decide_eq_true parts.1
  have transitions : ds.all (fun d =>
      decide (1 < d ∧ d ∣ e → C d * B (e / d) ≤ scale * B e)) = true := by
    apply list_all_true_of_forall
    intro d _
    apply decide_eq_true
    intro hd
    have member := subdivisorList_complete ps e primes product hd.2
    have entry := all_true_of_mem _ _ parts.2.2 member
    have implication : 1 < d → C d * B (e / d) ≤ scale * B e :=
      of_decide_eq_true entry
    exact implication hd.1
  simp only [parts.2.1, transitions] <;> rfl

theorem potentialChecksFast_sound (D : ℕ) (ps ds : List ℕ) (C B : ℕ → ℕ)
    (primes : ∀ p ∈ ps, p.Prime)
    (complete : ∀ e : ℕ, e ∣ D → e ∈ ds)
    (h : potentialChecksFast ps ds C B = true) :
    (∀ e : ℕ, e ∣ D → scale ≤ B e) ∧
    (∀ e : ℕ, e ∣ D → ∀ d : ℕ, 1 < d → d ∣ e →
      C d * B (e / d) ≤ scale * B e) :=
  potentialChecks_sound D ds C B complete
    (potentialChecksFast_implies ps ds C B primes h)

/-- A producer over only sub-divisors; duplicate entries do not change maxima. -/
def nextPotentialFast (ps : List ℕ) (C : ℕ → ℕ)
    (prior : List (ℕ × ℕ)) (e : ℕ) : ℕ :=
  (subdivisorList ps e).foldl (fun B d => if 1 < d then
    max B (ceilDiv (C d * lookup (e / d) prior) scale) else B) scale

def makePotentialsFast (ps ds : List ℕ) (C : ℕ → ℕ) : List (ℕ × ℕ) :=
  ds.foldl (fun prior e => (e, nextPotentialFast ps C prior e) :: prior) []

def makeBoundsFast (composite : ℕ → Bool) (s : State) : BoundsPacket :=
  let ds := sortedDivisors s
  let prices := makePrices composite s ds
  let potentials := makePotentialsFast s.tokens ds (fun d => lookup d prices)
  let pure := roundedPure composite s.lower
  { divisors := ds
    prices := prices
    potentials := potentials
    pure := pure
    combined := ceilDiv (lookup s.budget potentials * pure) scale }

def leafOKFast (composite : ℕ → Bool) (s : State) : Bool :=
  let p := makeBoundsFast composite s
  smallPureCheck composite &&
    priceChecks composite s p.divisors (fun d => lookup d p.prices) &&
    potentialChecksFast s.tokens p.divisors
      (fun d => lookup d p.prices) (fun e => lookup e p.potentials) &&
    purePriceChecks composite s.lower &&
    decide (p.combined * s.needDen < scale * s.needNum)

def searchFast (composite : ℕ → Bool) (fuel : ℕ) (s : State) : Bool :=
  close (leafOKFast composite) (children composite) fuel s

end FleetCertificate
