import PrimeIncrements

/-! # Extending a primorial cover with two new primes

Among the next six consecutive integers, two survive the fixed residue classes
for 2 and 3. Give their respective sites to the two fresh primes. This yields
the unconditional two-prime increment in Weeks, Hexagon 2610.00660v1,
Proposition on monotonicity in the prime index, for arbitrary residue covers. -/

namespace Fleet687.PrimeExtension

private def holes (t b c : ℕ) : List ℕ :=
  (List.range 7).filter (fun i => decide (1 ≤ i ∧ (t+i)%2 ≠ b ∧ (t+i)%3 ≠ c))

private def slot (j t b c : ℕ) : ℕ := (holes t b c)[j]?.getD 0

private theorem six :
    ∀ t ∈ List.range 6, ∀ b ∈ List.range 2, ∀ c ∈ List.range 3,
      ∀ i ∈ List.range 7, 1 ≤ i →
        (t+i)%2 = b ∨ (t+i)%3 = c ∨ i = slot 0 t b c ∨ i = slot 1 t b c := by
  decide +kernel

theorem extend_by_two_primes {x q r length : ℕ} (hx : 3 ≤ x)
    (xq : x < q) (qr : q < r) (pq : q.Prime) (pr : r.Prime)
    (covered : Green46.IsCoveredByResidues x length) :
    Green46.IsCoveredByResidues r (length+6) := by
  obtain ⟨a, cover⟩ := covered
  let t := length % 6
  let b := a 2 % 2
  let c := a 3 % 3
  let first := length + slot 0 t b c
  let second := length + slot 1 t b c
  let assignment := fun p : ℕ => if p = q then first else if p = r then second else a p
  have unchanged {p : ℕ} (bound : p ≤ x) : assignment p = a p := by
    have nq : p ≠ q := by omega
    have nr : p ≠ r := by omega
    simp only [assignment, if_neg nq, if_neg nr]
  refine ⟨assignment, fun n hn => ?_⟩
  obtain ⟨lo, hi⟩ := Finset.mem_Icc.mp hn
  by_cases old : n ≤ length
  · obtain ⟨p, bound, prime, hit⟩ := cover n (Finset.mem_Icc.mpr ⟨lo, old⟩)
    exact ⟨p, by omega, prime, by rwa [unchanged bound]⟩
  · let i := n - length
    have pos : n = length+i := by dsimp [i]; omega
    have ilo : 1 ≤ i := by dsimp [i]; omega
    have ismall : i < 7 := by dsimp [i]; omega
    have h2 : t+i ≡ length+i [MOD 2] :=
      Nat.ModEq.add_right i (Nat.ModEq.of_dvd (by decide : 2 ∣ 6) (Nat.mod_modEq length 6))
    have h3 : t+i ≡ length+i [MOD 3] :=
      Nat.ModEq.add_right i (Nat.ModEq.of_dvd (by decide : 3 ∣ 6) (Nat.mod_modEq length 6))
    rcases six t (List.mem_range.mpr (Nat.mod_lt _ (by decide))) b
        (List.mem_range.mpr (Nat.mod_lt _ (by decide))) c
        (List.mem_range.mpr (Nat.mod_lt _ (by decide))) i (List.mem_range.mpr ismall) ilo with
      byTwo | byThree | byFirst | bySecond
    · refine ⟨2, by omega, Nat.prime_two, ?_⟩
      rw [unchanged (by omega : 2 ≤ x), pos]
      exact h2.symm.trans byTwo
    · refine ⟨3, by omega, Nat.prime_three, ?_⟩
      rw [unchanged hx, pos]
      exact h3.symm.trans byThree
    · have atQ : assignment q = first := if_pos rfl
      have atFirst : n = first := by rw [pos, byFirst]
      exact ⟨q, qr.le, pq, by rw [atQ, atFirst]⟩
    · have nrq : r ≠ q := by omega
      have atR : assignment r = second := by simp only [assignment, if_neg nrq, if_pos rfl]
      have atSecond : n = second := by rw [pos, bySecond]
      exact ⟨r, le_rfl, pr, by rw [atR, atSecond]⟩

/-- Any pair of fresh primes increases the canonical maximum by at least six. -/
theorem two_prime_jump {x q r : ℕ} (hx : 3 ≤ x)
    (xq : x < q) (qr : q < r) (pq : q.Prime) (pr : r.Prime) :
    Erdos687.Y x + 6 ≤ Erdos687.Y r :=
  PublishedLower.lower_of_cover le_rfl (extend_by_two_primes hx xq qr pq pr (Quadratic.attained x))

private theorem sorted_extension {z : ℕ} :
    ∀ (qs : List ℕ) {x length : ℕ}, 3 ≤ x → x ≤ z →
      (∀ q ∈ qs, q.Prime ∧ q ≤ z) → (x::qs).Pairwise (· < ·) →
      Green46.IsCoveredByResidues x length →
      length + 6*(qs.length/2) + 2*(qs.length%2) ≤ Erdos687.Y z
  | [], _, _, _, xz, _, _, covered => by
    simpa using PublishedLower.lower_of_cover xz covered
  | [q], _, _, hx, _, allPrimes, order, covered => by
    obtain ⟨pq,qz⟩ := allPrimes q (by simp)
    have xq := (List.pairwise_cons.mp order).1 q (by simp)
    simpa using PublishedLower.lower_of_cover qz (extend_by_prime (by omega) xq pq covered)
  | q::r::rest, x, length, hx, _, allPrimes, order, covered => by
    have xq : x < q := (List.pairwise_cons.mp order).1 q (by simp)
    have qr : q < r := (List.pairwise_cons.mp order.tail).1 r (by simp)
    have pq := (allPrimes q (by simp)).1
    obtain ⟨pr,rz⟩ := allPrimes r (by simp)
    have block := extend_by_two_primes hx xq qr pq pr covered
    have remaining : ∀ p ∈ rest, p.Prime ∧ p ≤ z := fun p h =>
      allPrimes p (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))
    have tail := sorted_extension rest (x := r) (length := length+6)
      (by omega) rz remaining order.tail.tail block
    simp only [List.length_cons]
    omega

/-- Count all fresh primes, allocating two primes per complete six-site block. -/
theorem paired_count_increment {x z : ℕ} (hx : 3 ≤ x) (le : x ≤ z) :
    let k := ((Finset.Ioc x z).filter Nat.Prime).card
    Erdos687.Y x + 6*(k/2) + 2*(k%2) ≤ Erdos687.Y z := by
  let support := (Finset.Ioc x z).filter Nat.Prime
  have member {q : ℕ} (h : q ∈ support.sort) : x < q ∧ q ≤ z ∧ q.Prime := by
    have hs : q ∈ support := (Finset.mem_sort (· ≤ ·)).mp h
    obtain ⟨hi, prime⟩ := Finset.mem_filter.mp hs
    exact ⟨(Finset.mem_Ioc.mp hi).1, (Finset.mem_Ioc.mp hi).2, prime⟩
  have order : (x::support.sort).Pairwise (· < ·) :=
    List.pairwise_cons.mpr ⟨fun _ h => (member h).1, support.sortedLT_sort.pairwise⟩
  have result := sorted_extension support.sort hx le
    (fun _ h => ⟨(member h).2.2, (member h).2.1⟩) order (Quadratic.attained x)
  simpa only [Finset.length_sort] using result

#print axioms extend_by_two_primes
#print axioms two_prime_jump
#print axioms paired_count_increment

end Fleet687.PrimeExtension
